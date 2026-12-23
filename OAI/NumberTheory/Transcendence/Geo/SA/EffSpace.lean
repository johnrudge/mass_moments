module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffBasic
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform
public import OAI.NumberTheory.Transcendence.Eff.Nested
public import OAI.NumberTheory.Transcendence.Eff.MoreTools
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier

/-! # Effective semialgebraic spaces

* `saData X`: present a semialgebraic object by identification with a
  semialgebraic set. `spaceData X`: similarly as a space (homeomorphism).
  See `EffDefs` and binder macros in `EffMapDefs`.
* Effective constructions on such presentations, e.g., products,
  semialgebraic subsets.
* Crucially, on presented spaces the solvability of the `esa` task
  **is exactly** semialgebraicity over real algebraic numbers
  (`can_esa_iff`). The tactic `esa_sa` deduces this qualitative
  semialgebraicity via algorithms.
* For automation `esa_eff` see `EffBasic`.

At this level we use just the `ESABase` node for the primitive closure
operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Geo Topology

variable {X Y : Type} [SACoord X] [codeX : SACode X] [SACoord Y] [SACode Y]

namespace SAChart

omit [SACode X] in
lemma object (c : SAChart X) : SAObject ∅ X :=
  ⟨c.n, c.carrier, c.equiv, c.sa_mem, c.sa, c.sa_symm⟩

omit [SACode X] in
lemma space [TopologicalSpace X] (c : SAChart X)
    (h : Continuous c.equiv ∧ Continuous c.equiv.symm) : SASpace ∅ X :=
  ⟨c.n, c.carrier, ⟨c.equiv, h.1, h.2⟩, c.sa_mem, c.sa, c.sa_symm⟩

omit [SACode X] in
lemma embedding [TopologicalSpace X] (c : SAChart X)
    (h : Continuous c.equiv ∧ Continuous c.equiv.symm) :
    IsEmbedding (fun x => (c.equiv x).val) :=
  IsEmbedding.subtypeVal.comp
    (show X ≃ₜ c.carrier from ⟨c.equiv,h.1,h.2⟩).isEmbedding

attribute [sadef comp] sa_mem sa_symm

@[effect] theorem can_mk :
    Can (ECODE X, ALL [SACoord X], INPUT n,
      ALL (s : Set (Fin n → ℝ)) (e : X ≃ s) (hs : SA ∅ (fun x => x ∈ s))
        (he : SA ∅ e) (he' : SA ∅ e.symm),
      esa (fun x => x ∈ s) ⟶ₑ esa e ⟶ₑ esa e.symm ⟶ₑ
        getE (mk n s e hs he he')) := by
  eff_intro' X n s e hs he he'
  eff_rep
  dsimp
  eff

@[effect] theorem fields :
    Can (ECODE X, ALL [SACoord X], INPUT c : SAChart X,
      getE c.n ∧ₑ esa (fun x => x ∈ c.carrier) ∧ₑ esa c.equiv ∧ₑ esa c.equiv.symm) := by
  eff_intro' X c
  eff_change getE c
  eff

@[effect] theorem equiv_app [ESABase] :
    Can (ECODE D X, ALL [SACoord X], INPUT c : SAChart X,
      SAINPUT f : D → X, esa (fun d => c.equiv (f d))) := by
  eff_intro' D X c f
  eff_change esa (c.equiv ∘ f)
  esa_eff

end SAChart

lemma Can.saObject (h : Can (saData X)) : SAObject ∅ X :=
  (can_eSome_iff.mp h).elim fun c _ => c.object

lemma Can.saSpace [TopologicalSpace X] (h : Can (spaceData X)) : SASpace ∅ X :=
  (can_eFind_iff.mp h).elim fun c hc => c.space hc.1

@[effect 750] theorem spaceData.saData :
    Can (ESPACE X, saData X) := by
  eff_intro' X +h
  eff_obtain c _ := h
  eff_use c
  eff

lemma DNF.sa {V : Type} (d : DNF V) {k : Set ℝ} :
    SA k d.eval := by
  classical
  have h : SA k (fun x => ∃ l ∈ d.toFinset, ∀ i ∈ l.toFinset,
      i.2 = true ↔ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x i.1) :=
    SA.exists_mem_finset fun _ _ => SA.forall_mem_finset fun _ _ =>
      SA.iff SA.prop_const (SA.lt SA.zero (SA.mv_eval₂ _ SA.self fun _ => SA.intCast _))
  simp only [List.mem_toFinset] at h
  exact h

variable [ESABase]



/-! ## Correspondence for predicates -/

open SACode SACoord

lemma sa_pred_of_eval {p : X → Prop}
    (h : SA ∅ (eval : X → _)) (hp : Can (esa p)) :
    SA ∅ p := by
  have : Can (eraw p) := by eff_apply ESABase.raw; eff
  obtain ⟨d,hd,_⟩ := can_eFind_iff.mp this
  exact (d.sa.comp h).congr' hd

lemma can_pred_of_raw {p : X → Prop}
    (h : ∀ a : X → ℝ, isCoord a → Can (esa a)) (hp : SA.Raw ∅ p) :
    Can (esa p) := by
  induction hp generalizing codeX with
  | atom hr ha hb hc =>
    have := h _ ha
    have := h _ hb
    have := h _ hc
    cases hr with
    | param _ hx => exact hx.elim
    | _ => esa_eff
  | and _ _ i j =>
    have := i h
    have := j h
    esa_eff
  | not _ i =>
    have := i h
    esa_eff
  | @ex X _ p _ i =>
    have : Can (esa p) := i (by
      rintro _ (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
      · have := h _ ha
        esa_eff
      · obtain rfl : b = id := hb
        esa_eff)
    esa_eff

lemma pred_cart_sub {n : ℕ} {s : Set (Fin n → ℝ)} {p : s → Prop} :
    Can (esa p) ↔ SA ∅ p := by
  constructor
  · apply sa_pred_of_eval
    exact SA.pi (fun q => SA.self.val.app q.1)
  · intro hp
    refine can_pred_of_raw ?_ hp.raw
    rintro _ ⟨_,⟨i,c,hc,rfl⟩,rfl⟩
    obtain rfl : c = id := hc
    have : Eff i := Can.of_finData (by eff) i
    esa_eff

lemma can_pred_iff (h : Can (saData X)) {p : X → Prop} :
    Can (esa p) ↔ SA ∅ p := by
  obtain ⟨c,hc⟩ := can_eSome_iff.mp h
  have eq : (fun x => p (c.equiv.symm (c.equiv x))) = p := by simp
  constructor
  · intro hp
    have : SA ∅ (fun y => p (c.equiv.symm y)) :=
      pred_cart_sub.mp (by esa_eff)
    rw [← eq]
    exact this.comp c.sa
  · intro hp
    have : Can (esa (fun y => p (c.equiv.symm y))) :=
      pred_cart_sub.mpr (hp.comp c.sa_symm)
    rw [← eq]
    esa_eff

/-! ## Building spaces

The main criterion:
* qualitatively an SAObject
* effective quantification
* effective semialgebraic embedding into an existing presented space
  (or real coordinates)

gives a presentation, by computing the range and chart maps.
-/

namespace spaceData











end spaceData

namespace saData

omit [ESABase] in
/-- Promote to a space by the topology induced from a chart. -/
theorem topology :
    Can (ESA X, SOME [TopologicalSpace X], spaceData X) := by
  eff_intro' X +h
  eff_obtain c := h
  let t := TopologicalSpace.induced c.equiv inferInstance
  eff_use t
  eff_use c
  · eff
  · let e := c.equiv.toHomeomorphOfIsInducing ⟨rfl⟩
    exact ⟨e.continuous,e.symm.continuous⟩







end saData

/-! ## Full correspondence -/






namespace Tactic

variable {k : Set ℝ}


omit [ESABase] in
lemma object_general (h : Can (saData X)) : SAObject k X :=
  h.saObject.mono (Set.empty_subset _)

omit [ESABase] in
lemma space_general [TopologicalSpace X] (h : Can (spaceData X)) : SASpace k X :=
  h.saSpace.mono (Set.empty_subset _)

/-- Prove qualitative semialgebraicity on presented spaces using `esa_eff`.
Also works with algorithm hypotheses local to an `eff` proof.
Accepts the same options as `esa_eff`. -/
macro &"esa_sa" opts:effOpts : tactic =>
  `(tactic|
    (first
      | apply sa_general
      | apply object_general
      | apply space_general)
    <;> (eff_nested; esa_eff $opts:effOpts))

end Tactic




/-! ## First-order topological predicates -/

namespace esa
open Filter


omit [ESABase] in
@[effect] theorem eventually :
    Can (ECODE D, ALL (X : Type) (p : D → X → Prop) (l : D → Filter X),
      esa (fun d => {x | p d x} ∈ l d) ⟶ₑ esa (fun d => ∀ᶠ x in l d, p d x)) := by
  unfold Filter.Eventually
  eff

@[effect] theorem frequently :
    Can (ECODE D, ALL (X : Type) (p : D → X → Prop) (l : D → Filter X),
      esa (fun d => ∀ᶠ x in l d, ¬ p d x) ⟶ₑ esa (fun d => ∃ᶠ x in l d, p d x)) := by
  unfold Filter.Frequently
  esa_eff





















end esa

end OAI.NumberTheory.Transcendence.Effective
