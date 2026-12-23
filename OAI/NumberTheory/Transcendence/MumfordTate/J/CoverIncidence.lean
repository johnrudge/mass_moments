module

public import OAI.NumberTheory.Transcendence.Eff.AlgDefs
public import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import OAI.NumberTheory.Transcendence.Eff.MoreData
public import OAI.NumberTheory.Transcendence.Groups.Group.Image
public import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
public import OAI.NumberTheory.Transcendence.Fields.TopAuto
public import Mathlib.LinearAlgebra.Matrix.Basis
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
public import OAI.NumberTheory.Transcendence.Groups.Group.Word
public import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.TensorProduct.Maps
public import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
public import OAI.NumberTheory.Transcendence.Groups.Group.Descent
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup
public import OAI.NumberTheory.Transcendence.Groups.Motion.Power
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import OAI.NumberTheory.Transcendence.Groups.Tangent.Rank
import OAI.NumberTheory.Transcendence.Groups.Tangent.Scalar

/-!
# Convolution and incidence for maximal covers

The universal property gives lift saturation, even relative to a map seeing
the generating cocharacters only up to conjugation. We get an irreducible
self-incidence for some convolution power. This gives the `incidence`
part of `MaximalCoverTheory`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Set Matrix

section pi

variable {ι X : Type} [Preaffine X]

lemma zIrreducible_power (ι : Type) [Fintype ι]
    (hx : ZIrreducible (univ : Set X)) : ZIrreducible (univ : Set (ι → X)) := by
  classical
  obtain ⟨x, _⟩ := hx.nonempty
  let partialProd (s : Finset ι) := {a : ι → X | ∀ i, i ∉ s → a i = x}
  suffices ∀ s, ZIrreducible (partialProd s) by
    simpa [partialProd] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : partialProd ∅ = {fun _ => x} := by ext; simp [partialProd, funext_iff]
    rw [this]
    exact zIrreducible_singleton
  | @insert i s _ ih =>
    let f (p : X × (ι → X)) (j : ι) := if i = j then p.1 else p.2 j
    have rf : Regular f := by
      rw [regular_pi_iff]
      intro j
      by_cases h : i = j
      · simpa only [f, ite_eq_left h] using regular_fst
      · simp only [f, ite_eq_right h]
        exact (regular_apply j).comp regular_snd
    have eq : partialProd (insert i s) = f '' (univ ×ˢ partialProd s) := by
      refine Subset.antisymm ?_ ?_
      · intro a ha
        refine ⟨(a i, fun j => if i = j then x else a j), ⟨trivial, fun j hj => ?_⟩, ?_⟩
        · by_cases e : i = j
          · simp [e]
          · simp only [ite_eq_right e]; exact ha j (by simp [Ne.symm e, hj])
        · funext j
          by_cases e : i = j <;> simp [f, e]
      · rintro _ ⟨⟨b, a⟩, ⟨_, ha⟩, rfl⟩ j hj
        simp only [Finset.mem_insert, not_or] at hj
        simpa [f, Ne.symm hj.1] using ha j hj.2
    rw [eq]
    exact (hx.prod ih).image rf

variable [Group X] [RegularMul X] [Affine X]

lemma zdim_univ_power [Fintype ι] :
    zdim (univ : Set (ι → X)) = Fintype.card ι * zdim (univ : Set X) := by
  rw [← finrank_tangent_group (1 : ι → X), (ZTangent.piEquiv (1 : ι → X)).finrank_eq,
    Module.finrank_pi_fintype]
  simp [finrank_tangent_group]


end pi

/-! ## Products indexed by Fin -/

section seq

variable {N M : ℕ} {X Y Z : Type} [Monoid Y] [Monoid Z]

def seqProd (v : Fin N → Y) : Y := (List.ofFn v).prod

lemma seqProd_zero (v : Fin 0 → Y) : seqProd v = 1 := by simp [seqProd]

lemma seqProd_succ (v : Fin (N + 1) → Y) :
    seqProd v = v 0 * seqProd (fun i => v i.succ) := by rw [seqProd, List.ofFn_succ]; rfl

lemma map_seqProd (f : Y →* Z) (v : Fin N → Y) :
    f (seqProd v) = seqProd (fun i => f (v i)) := by rw [seqProd, seqProd, map_list_prod, List.map_ofFn]; rfl

lemma seqProd_add (v : Fin (N + M) → Y) :
    seqProd v = seqProd (fun i => v (Fin.castAdd M i)) *
      seqProd (fun i => v (Fin.natAdd N i)) := by rw [seqProd, List.ofFn_add, List.prod_append]; rfl

open scoped Pointwise

lemma seqProd_one : seqProd (fun _ : Fin N => (1 : Y)) = 1 := by
  induction N with
  | zero => exact seqProd_zero _
  | succ N ih => rw [seqProd_succ, ih, mul_one]

lemma seqProd_single (v : Fin N → Y) (i : Fin N) (h : ∀ j, j ≠ i → v j = 1) :
    seqProd v = v i := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    rw [seqProd_succ]
    cases i using Fin.cases with
    | zero =>
      have : (fun j : Fin N => v j.succ) = fun _ => 1 := funext fun j => h _ j.succ_ne_zero
      rw [this, seqProd_one, mul_one]
    | succ i =>
      rw [h 0 i.succ_ne_zero.symm, one_mul]
      exact ih _ i (fun j hj => h _ (by simpa))

lemma range_seqProd (f : Fin N → X → Y) :
    range (fun x : Fin N → X => seqProd (fun i => f i (x i))) =
      seqProd (fun i => range (f i)) := by
  induction N with
  | zero =>
    simp only [seqProd_zero]
    exact range_const
  | succ N ih =>
    rw [seqProd_succ, ← ih]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      simp only [seqProd_succ]
      exact Set.mul_mem_mul (mem_range_self _) ⟨(fun i => x i.succ), rfl⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨Fin.cons u x, by simp [seqProd_succ]⟩

lemma seqProd_const (y : Y) : seqProd (fun _ : Fin N => y) = y ^ N := by
  induction N with
  | zero => rw [seqProd_zero, pow_zero]
  | succ N ih => rw [seqProd_succ, ih, pow_succ']




variable [Preaffine X] [Preaffine Y] [RegularMul Y]

lemma regular_seqProd {f : Fin N → X → Y} (h : ∀ i, Regular (f i)) :
    Regular fun x => seqProd (fun i => f i x) := by
  induction N with
  | zero => simp only [seqProd_zero]; exact regular_const
  | succ N ih =>
    simp only [seqProd_succ]
    exact (h _).mul (ih (f := fun i => f i.succ) (fun _ => h _))


lemma regular_append : Regular (fun p : (Fin N → X) × (Fin M → X) => Fin.append p.1 p.2) := by
  rw [regular_pi_iff]
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (regular_apply i).comp regular_fst
  | right i =>
    simp only [Fin.append_right]
    exact (regular_apply i).comp regular_snd

end seq

/-! ## Incidence after convolution -/

variable {X Y : Type} [Preaffine X] [Group Y] [Preaffine Y] {f : X → Y} {o : X}



lemma finite_ker_comp {A B C : Type} [Group A] [Group B] [Group C]
    {q : B →* C} {p : A →* B} (hs : Function.Surjective p)
    (hq : (q.ker : Set B).Finite) (hp : (p.ker : Set A).Finite) :
    ((q.comp p).ker : Set A).Finite := by
  choose l hl using hs
  open scoped Pointwise in
    refine ((hq.image l).mul hp).subset fun x hx =>
      ⟨_, ⟨p x, hx, rfl⟩, (l (p x))⁻¹ * x, by simp [hl], mul_inv_cancel_left ..⟩


variable {n : Type} [DecidableEq n] [Fintype n]




/-! ## Geometric covers -/


namespace GeoCover









variable {D : Type} [Preaffine D]







end GeoCover

variable {N : ℕ}







end OAI.NumberTheory.Transcendence.MumfordTate.J
