module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Saturated
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Poly
public import OAI.NumberTheory.Transcendence.Eff.Determinism

/-! # Symbolic computation

A logic for computing with coherent formulas. We can work with a single
model, executing algorithms (using the very same eff framework as usual)
and reasoning mathematically. The uniformity in the model is crucial here.
Typical use:

* To check validity of a statement of sequent form, use `Every` (or
  `EveryAC`) and symbolically compute the statement.
* To produce a coherent formula for a predicate, symbolically compute it.
* Statements may include quantifiers over tuples and even (later) scheme
  points.

Symbolic computation can make full use of the mathematical context,
e.g., we may short-circuit conjunctions and thus make use of a
hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open PP

section
variable {R A : Type} [CommRing R] [CommRing A]

/-- A context of symbolic variables and their values in our model. -/
structure Ctx (ρ : R →+* A) where
  {I : Type}
  [rep : ERep I]
  val : I → A

attribute [instance] Ctx.rep

variable {ρ : R →+* A}

@[implicit_reducible]
def Ctx.snoc (G : Ctx ρ) {ι : Type} [ERep ι] (a : ι → A) : Ctx ρ :=
  ⟨Sum.elim G.val a⟩

abbrev Ctx.push (G : Ctx ρ) (x : A) :=
  G.snoc (fun _ : Unit => x)

/-- Data that H is an extension of G. Include a partial inverse
for recovering finite data (enumeration). -/
def kExt (G H : Ctx ρ) : ETask :=
  FIND p : (G.I → H.I) × (H.I → Option G.I),
    H.val ∘ p.1 = G.val ∧ ∀ i, p.2 (p.1 i) = some i

variable [ERep R]








end

/-! ## Extensions -/

local macro "CTX0 " R:ident A:ident r:ident G:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) ($A:ident : Type) [CommRing $R] [CommRing $A]
        ($r:ident : $R →+* $A) ($G:ident : Ctx $r), $t)

/-- Binder for symbolic contexts. -/
scoped macro "SYMB " R:ident A:ident r:ident G:ident ", " t:term : term =>
  `(RR $R, ALL ($A:ident : Type) [CommRing $A]
        ($r:ident : $R →+* $A) ($G:ident : Ctx $r), $t)

/-- Binder: in every extension. -/
scoped macro "EXTENDING " G:term:max ppSpace H:ident ", " t:term : term =>
  `(ALL $H:ident, kExt $G $H ⟶ₑ $t)

@[scoped effect high] lemma ext_refl :
    Can (CTX0 R A ρ G, kExt G G) := by
  eff_intro' R A ρ G
  eff_use (id,some)
  · eff
  · exact ⟨rfl,fun _ => rfl⟩

lemma ext_trans :
    Can (CTX0 R A ρ G, EXTENDING G H, EXTENDING H K, kExt G K) := by
  eff_intro' R A ρ G H +h K +k
  eff_obtain p hp := h
  eff_obtain q hq := k
  eff_use (q.1 ∘ p.1, fun i => (q.2 i).bind p.2)
  · eff
  · exact ⟨by dsimp only; rw [← Function.comp_assoc,hq.1,hp.1],
      fun i => by simp [hq.2,hp.2]⟩

@[scoped effect] lemma ext_snoc :
    Can (CTX0 R A ρ G, EXTENDING G H, IDX ι, ALL a : ι → A, kExt G (H.snoc a)) := by
  eff_intro' R A ρ G H +h ι a
  eff_apply ext_trans R A ρ G H
  · eff
  · eff_use (Sum.inl, Sum.elim some (fun _ => none))
    · eff
    · exact ⟨rfl,fun _ => rfl⟩

lemma ext_lift :
    Can (CTX0 R A ρ G, EXTENDING G H, IDX ι, ALL a : ι → A,
      kExt (G.snoc a) (H.snoc a)) := by
  eff_intro' R A ρ G H +h ι a
  eff_obtain p hp := h
  eff_use (Sum.map p.1 id, Sum.elim (fun i => (p.2 i).map Sum.inl) (some ∘ Sum.inr))
  · eff
  · constructor
    · dsimp only [Ctx.snoc]
      rw [Sum.elim_comp_map, hp.1, Function.comp_id]
    · rintro (i | i)
      · change Option.map _ (p.2 (p.1 i)) = _
        rw [hp.2]; rfl
      · rfl

lemma ext_finData :
    Can (CTX0 R A ρ G, EXTENDING G H, finData H.I ⟶ₑ finData G.I) := by
  eff_intro' R A ρ G H +h
  eff_obtain p hp := h
  eff_split
  · eff_intro i j
    eff_via p.1 i = p.1 j
    · eff
    · apply propext
      exact ⟨fun e => Option.some.inj (by rw [← hp.2,e,hp.2]),congrArg _⟩
  · eff_obtain l hl : listAll H.I
    · eff
    eff_use l.filterMap p.2
    · eff
    · exact fun i => List.mem_filterMap.mpr ⟨_,hl _,hp.2 i⟩

/-! ## Weakening -/





/-! ## Connectives -/















/-! ## Quantifiers over ring tuples -/




open Tactic in
theorem viaIff {s : EEnv} {e : EProg} {t : Prop → ETask} {p : Prop}
    (q : Prop) (alg : Runs s e (t q)) (h : q ↔ p) : Runs s e (t p) :=
  (propext h) ▸ alg

/-- For kP/kS (or other tasks ending in a proposition argument),
replace by equivalent proposition. -/
macro &"eff_kvia " q:term : tactic =>
  `(tactic| (eff_start; refine viaIff $q ?_ ?_))


end OAI.NumberTheory.Transcendence.Effective.Symbolic
