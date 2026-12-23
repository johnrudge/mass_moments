module

public import OAI.NumberTheory.Transcendence.ACF.Defs
public import OAI.NumberTheory.Transcendence.Eff.Finite

@[expose] public section
namespace OAI.NumberTheory.Transcendence.ACF
open Effective

noncomputable section

/-- Symbolic map of represented types, from a base scene onward.
Input conventions for this argument are different from Pi representation:
here the input must be *symbolically* given itself. -/
def sym {w : World} {X Y : Type} [SRep w X] [SRep w Y]
    (Γ : Scene w) (f : X → Y) : ETask :=
  ALL (δ : Scene w) (x : X), arity (Γ.push δ) ⟶ₑ sd (Γ.push δ) x ⟶ₑ sd (Γ.push δ) (f x)



end

/-! ## Tactic -/

namespace Solver
open Lean Meta
open OAI.NumberTheory.Transcendence.Effective.Tactic
open OAI.NumberTheory.Transcendence.Effective.Tactic.Search

lemma via (s : EEnv) (e : EProg) (w : World) (X : Type) [SRep w X] (Γ : Scene w)
    (x y : X) (h : Runs s e (sd Γ y)) (he : y = x) :
    Runs s e (sd Γ x) := he ▸ h

meta section

structure Shape where
  w : Expr
  X : Expr
  inst : Expr
  scene : Expr
  val : Expr

def Shape.task (t : Shape) :=
  mkApp5 (mkConst ``sd) t.w t.X t.inst t.scene t.val

def shape (A : Expr) : Shape :=
  ⟨A.getArg! 0, A.getArg! 1, A.getArg! 2, A.getArg! 3, A.getArg! 4⟩

def getShape (A : Expr) : MetaM Shape := withDefault do
  let some t ← whnfUntil A ``sd | throwError "expected sd"
  return shape t

def Shape.raw? (t : Shape) : MetaM (Option Expr) := withDefault do
  let i ← whnf t.inst
  unless i.isAppOfArity ``SRep.mk 4 do return none
  return some <| (mkApp2 (i.getArg! 2) t.scene t.val).headBeta

def root : DiscrTree.Key := .const ``sd 5

def separate (rules : RuleTree) : RuleTree × RuleTree :=
  if let some trie := rules.root.find? root then
    let s : RuleTree := {}
    ({ root := rules.root.erase root }, { root := s.root.insert root trie })
  else (rules, {})

def candidates (rules : RuleTree) (A : Expr) : MetaM (Array Rule) := do
  let path ← Index.encode { locals := ← getLCtx, pattern := false } A
  return (Index.lookup rules path).mergeSort Rule.before

partial def weakened (solve : Solve) (t : Shape) : SearchM Result := withIncRecDepth do
  let c := t.scene.headBeta
  unless c.isAppOfArity ``Scene.push 3 do return none
  let t' := {t with scene := c.getArg! 1}
  let r ← go t'
  let some ev := r | return none
  let h := mkApp8 (mkConst ``SRep.weaken) t.w t.X t.inst t'.scene c.appArg! t.val
    (mkApp2 (mkConst ``EProg.run) ev.prog (← here)) ev.proof
  return some ⟨ev.prog, h⟩
where
  -- Only try weakening from an actual local rule; don't re-enter
  -- the entire search at every prefix, e.g. to prove a quantifier.
  go (t' : Shape) : SearchM Result := do
    for rule in ← candidates (← read).localRules t'.task do
      if let some ev ← viaRule solve rule t'.task then return some ev
    weakened solve t'

/-- Function-like types with the symbolic representation via
ordinary-input functions. Also peels projections through such types. -/
def viaApp (solve : Solve) (t : Shape) : SearchM Result := do
  let .app f x := t.val | return none
  let T ← inferType f
  let u ← getLevel T
  unless ← isLevelDefEq u 1 do return none
  let .some i ← trySynthInstance (mkApp2 (mkConst ``SRep) t.w T) | return none
  let ft := {t with X := T, inst := i, val := f}
  let some r ← ft.raw? | return none
  let .all scope true ← form r | return none
  let mode := (← read).config.transparency
  unless ← withTransparency mode (do isDefEq scope.α (← inferType x)) do return none
  let .arrow A B ← form (scope.atArg x) | return none
  let ok ← withTransparency mode do
    if B.isAppOf ``sd then isDefEq B t.task
    else
      let some tRaw ← t.raw? | return false
      isDefEq B tRaw
  unless ok do return none
  let some fe ← solve ft.task | return none
  let some xe ← solve A | return none
  return some ((fe.spec x).apply (← here) A B xe)

def unfoldVal (v : Expr) (names : Array Name) : MetaM Expr := withReducible do
  let z ← whnfCore v
  if v != z then return z
  let user := v.getAppFn.constName?.any (names.contains ·)
  let z? ← if user then withDefault (unfoldDefinition? v) else unfoldDefinition? v
  if let some z := z? then whnfCore z else return v

def hook (globalSd : RuleTree) : Hook := fun solve A => do
  unless A.isAppOfArity ``sd 5 do return none
  let t := shape A
  let val ← strip t.val
  if val != t.val then return ← solve {t with val}.task
  if let some ev ← weakened solve t then return some ev
  let (normal, late) := (← candidates globalSd A).partition (·.priority > 0)
  for rule in normal do
    if let some ev ← viaRule solve rule A then return some ev
  if t.val.isLambda && t.inst.headBeta.isAppOf ``SRep.pi then
    if let some r ← t.raw? then
      if let some ev ← solve r then return some ev
  if let some ev ← viaApp solve t then return some ev
  let v ← unfoldVal t.val (← read).config.unfoldValues
  if t.val != v then
    if let some ev ← solve {t with val := v}.task then return some ev
  for rule in late do
    if let some ev ← viaRule solve rule A then return some ev
  return none

open Elab Lean.Elab.Tactic

/-- Like `eff` (same conventions/limitations), adding sd-specific steps:
weakening of local hypotheses, Pi application, lambda introduction,
abbreviation unfolding (`unfoldVal` options like `eff`). -/
elab &"acf_eff" opts:effOpts : tactic =>
  holeTactic fun hole => do
    let (cfg, rules) ← parseEffOpts opts
    let (other, symRules) := separate rules
    solveHole hole cfg other (hook symRules)
    return []

elab &"acf_rep" h:(effLoc)? : tactic =>
  holeTactic fun hole =>
    changeTask hole (fun e => do
      let some r ← (← getShape e).raw? | throwError "cannot unfold sd"
      return r) (readLoc h)

elab &"acf_via " val:term : tactic => holeTactic fun hole => do
  let t ← getShape hole.task
  let (y, gs) ← elabWithHoles val t.X
  let g ← mkHole hole.env hole.slot {t with val := y}.task (← hole.goal.getTag)
  let h ← hole.newProof (← mkEq y t.val)
  setProof hole.goal <| mkAppN (mkConst ``via)
    #[hole.env, mkMVar hole.slot, t.w, t.X, t.inst, t.scene, t.val, y, mkMVar g.goal, h]
  return gs ++ [g.goal, h.mvarId!]

end
end Solver

noncomputable section

namespace Scene
variable {w : World}

@[simp] lemma push_empty (Γ : Scene w) : Γ.push (empty w) = Γ := by
  cases Γ
  unfold push empty
  congr 1
  funext i
  exact Fin.append_left _ _ i

lemma ext_cast {Γ δ : Scene w} (h : Γ.n = δ.n)
    (he : Γ.vars = δ.vars ∘ Fin.cast h) : Γ = δ := by
  cases Γ
  cases δ
  cases h
  exact congrArg _ he

@[simp] lemma empty_push (Γ : Scene w) : (empty w).push Γ = Γ := by
  symm
  refine ext_cast (Nat.zero_add _).symm (funext fun i => ?_)
  rw [Function.comp_apply]
  simp [push, empty]

lemma push_assoc (Γ δ ε : Scene w) : (Γ.push δ).push ε = Γ.push (δ.push ε) :=
  ext_cast (Nat.add_assoc ..) (Fin.append_assoc ..)

class IsPrefix (Γ δ : Scene w) : Prop where
  out : ∃ ε, δ = Γ.push ε

instance (Γ : Scene w) : IsPrefix Γ Γ := ⟨empty w, (push_empty Γ).symm⟩

instance (Γ : Scene w) : IsPrefix (empty w) Γ := ⟨Γ, (empty_push Γ).symm⟩

instance (Γ δ ε : Scene w) [h : IsPrefix Γ δ] : IsPrefix Γ (δ.push ε) := by
  obtain ⟨η, rfl⟩ := h.out
  exact ⟨η.push ε, push_assoc ..⟩

end Scene


lemma sym_prefix : Can (ALL (w : World) (X Y : Type) [SRep w X] [SRep w Y]
    (Γ : Scene w) (f : X → Y), sym Γ f ⟶ₑ
    ALL (δ : Scene w) [Γ.IsPrefix δ] (x : X), arity δ ⟶ₑ sd δ x ⟶ₑ sd δ (f x)) := by
  eff_intro w X Y _ _ Γ f h δ p
  obtain ⟨ε, he⟩ := p.out
  rw [he]
  eff_apply h ε

lemma weaken : Can (ALL (w : World) (X : Type) [SRep w X] (Γ : Scene w) (x : X),
    sd Γ x ⟶ₑ ALL (δ : Scene w) [Γ.IsPrefix δ], sd δ x) := by
  eff_intro w X _ Γ x _ δ p
  obtain ⟨ε, he⟩ := p.out
  rw [he]
  acf_eff



@[effect] lemma arity_empty : Can (ALL w, arity (Scene.empty w)) := by
  eff_intro w
  eff_change getE (0 : ℕ)
  eff

@[effect] lemma arity_push : Can (ALL (w : World) (Γ δ : Scene w),
    arity Γ ⟶ₑ arity δ ⟶ₑ arity (Γ.push δ)) := by
  eff_intro w Γ δ _ _
  eff_change getE (Γ.n + δ.n)
  eff

/-! ## Logical rules -/













section

/-- Effective symbolic map across all scenes. -/
def mapper (w : World) {X Y : Type} [SRep w X] [SRep w Y] (f : X → Y) :=
  ALL (Γ : Scene w) (x : X), arity Γ ⟶ₑ sd Γ x ⟶ₑ sd Γ (f x)




@[effect 0] lemma sd_nat : Can (ALL (w : World) (Γ : Scene w), INPUT n : ℕ, sd Γ n) := by
  eff_intro w Γ n
  acf_rep
  eff

@[effect 0] lemma sd_int : Can (ALL (w : World) (Γ : Scene w), INPUT n : ℤ, sd Γ n) := by
  eff_intro w Γ n
  acf_rep
  eff

@[effect] lemma sd_unit : Can (ALL (w : World) (Γ : Scene w) (x : Unit), sd Γ x) := by
  eff_intro w Γ x
  acf_rep
  eff

@[effect] lemma sd_sub_mk : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (p : X → Prop) (x : X) (h : p x),
    sd Γ x ⟶ₑ sd Γ (⟨x,h⟩ : Subtype p)) := by
  eff_intro w Γ X _ p x h _
  eff_change sd Γ x
  acf_eff

@[effect] lemma sd_sub_val : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X] (p : X → Prop) (x : Subtype p),
    sd Γ x ⟶ₑ sd Γ x.val) := by
  eff_intro w Γ X _ p x _
  eff_change sd Γ x
  acf_eff

@[effect] lemma sd_pair : Can (ALL (w : World) (Γ : Scene w)
    (X Y : Type) [SRep w X] [SRep w Y] (x : X) (y : Y),
    sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (x,y)) := by
  eff_intro w Γ X Y _ _ x y _ _
  acf_rep
  acf_eff

@[effect] lemma sd_fst : Can (ALL (w : World) (Γ : Scene w)
    (X Y : Type) [SRep w X] [SRep w Y] (x : X × Y), sd Γ x ⟶ₑ sd Γ x.1) := by
  eff_intro w Γ X Y _ _ x h
  acf_rep at h
  acf_eff

@[effect] lemma sd_snd : Can (ALL (w : World) (Γ : Scene w)
    (X Y : Type) [SRep w X] [SRep w Y] (x : X × Y), sd Γ x ⟶ₑ sd Γ x.2) := by
  eff_intro w Γ X Y _ _ x h
  acf_rep at h
  acf_eff







end






@[effect 200] lemma sd_ite_static : Can (ALL (w : World) (Γ : Scene w)
    (X : Type) [SRep w X], INPUT p : Prop, ALL [Decidable p] (x y : X),
    sd Γ x ⟶ₑ sd Γ y ⟶ₑ sd Γ (if p then x else y)) := by
  eff_intro w Γ X _ p _ x y _ _
  eff_cases h : p
  · eff
  · rw [ite_eq_left h]
    eff
  · rw [ite_eq_right h]
    eff











/-!
## Usage notes

* Most users need a `[ACF.Logic]` parameter to the whole lemma.
* Use `acf_eff` to automate. This extends `eff`; same caveats as in
  Eff.Tactic (closed terms, outer vs inner scope, etc.).
* Add `@[effect]` rules (not acf-specific attribute).
  For operations on represented objects, a rule concludes `sd Γ ...`,
  with static inputs as `INPUT` and symbolic ones as `ALL` plus
  arrows from `sd Γ ...`. Usually assume arity (`arity Γ`),
  and `finData` for finite index sets. Lean's `ℕ`, `ℤ` have static
  representations but automation distinguishes `sd` and `getE`:
  it knows `getE` suffices for `sd` but won't automatically go back.
* Don't give a rule stripping arity: arity is needed for quantifier
  steps, for example. Conversely, use `desc` or `describe` in top-level
  goals; those have no scene parameter.
* Tactics:
  * `acf_rep` or `acf_rep at h` unfolds symbolic representation.
    Necessary e.g. to construct a description of a new type.
  * `acf_via y` like `eff_via`: for `sd Γ x`, via producing y then
    proving y = x.
* `sym Γ f`: ask that the function operate symbolically in this
  scene and all larger ones. The task unfolds with a binder for a
  scene extension δ. E.g., this can be used for quantification,
  where one works in a bigger context under a binder. To use a
  hypothesis of this form in the *same* scene or after multiple
  push steps, see `sym_prefix`. For predicates it's typically
  easiest to offer hypotheses as `sd Γ` on a Set.
* `mapper w f`: similar, everywhere. There is no weakening
  bookkeeping.
* Search at `sd` tasks:
  * locals (direct)
  * weakening local rule conclusions along pushes
  * effect rules positive priority
  * lambda intro (syntactic lambda with representation `SRep.pi`)
  * application (if representation permits, e.g. functions, matrices)
  * unfold abbreviation / reduce / user-specified `unfoldVal`
  * effect rules priority 0 (e.g., `getE` of a proposition
    implies `sd`)
  * generic eff fallbacks
* Weakening: local rules whose *conclusion* can prove a description
  at a prefix of the current scene (syntactic pushes) may still be
  used. Assumptions of such rules also need to be established as is,
  e.g. if the rule needs arity in the smaller scene, make sure it's
  available. Prefer systematic rules that work at any scene.
* To compute symbolic equality, make a lemma for `equality`.
  To quantify a type, give a `present` lemma (e.g. using
  `present_surj`). To use if-then-else with symbolic condition, give
  a `branch` lemma. For each kind, examples in this file.
* `Logic.identify`: if a field element x has the graph of its equality
  with a fresh variable definable, it's itself symbolically given.
-/

end
end OAI.NumberTheory.Transcendence.ACF
