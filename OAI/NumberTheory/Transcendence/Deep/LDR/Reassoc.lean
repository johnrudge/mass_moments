module

public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cone
public import OAI.NumberTheory.Transcendence.Geo.Cx.Trunc
public import Mathlib.Tactic.Abel
public import OAI.NumberTheory.Transcendence.Geo.Cx.Tensor
public import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTrunc
public import OAI.NumberTheory.Transcendence.Deep.Absolute.NIso
import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC
import OAI.NumberTheory.Transcendence.Deep.Absolute.LocInput

/-!
# Reassociating the rational beta source

We give the chain isomorphism and identify its action
on cohomology with `PP.pay` on the integral locus.
-/

public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.LDR.Reassoc

open Arith.Local PP Function

private lemma nIso_natural {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    {σ : R →+* S} (h : Inversion (p : R) σ) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →+ N) (hf : IsBC σ f) :
    NIso p f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsLocalization.Away (p : R) S := (Inversion.iff _).mp h
  have : IsScalarTower R S N := IsScalarTower.of_compHom _ _ _
  let l : M →ₗ[R] N := ⟨f.toAddHom, hf.map_smul⟩
  exact NIso.of_isLocalized ((isLocalizedModule_iff_isBaseChange _ S l).mpr
    (IsBC.isBaseChange hf))

open scoped nonZeroDivisors in
private lemma ratBC {p : ℕ} (hp : p ≠ 0) {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module ℚ N] (f : M →+ N) (h : NIso p f) :
    IsBC (algebraMap ℤ ℚ) f := by
  have d (n : ℕ) : ((p ^ n : ℕ) : ℤ) ∈ ℤ⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact_mod_cast pow_ne_zero n hp
  refine ((isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ f.toIntLinearMap).mp ?_).isBC
  constructor
  · rintro ⟨x, hx⟩
    rw [Module.End.isUnit_iff]
    change Bijective (x • · : N → N)
    simp_rw [← Int.cast_smul_eq_zsmul ℚ]
    exact IsUnit.smul_bijective (Ne.isUnit (by
      exact_mod_cast nonZeroDivisors.ne_zero hx))
  · intro y
    obtain ⟨n, x, e⟩ := h.surj y
    exact ⟨(x, ⟨_, d n⟩), (natCast_zsmul ..).trans e.symm⟩
  · intro x y e
    obtain ⟨n, e'⟩ := h.eq e
    exact ⟨⟨_, d n⟩, (natCast_zsmul ..).trans (e'.trans (natCast_zsmul ..).symm)⟩

section Group
variable (p : ℕ) [Fact p.Prime] (L : ℕ∞) (A : Type*) [AddCommGroup A] [Module ℤ_[p] A]



private abbrev src := PC p L ⊗[ℤ_[p]] A
private abbrev dst := TC p L ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] A)





end Group

open Cx

variable (p : ℕ) [Fact p.Prime]

/-! ## Extra scalar action on the étale complex -/

section Padic

variable (C : Cx) [C.Scalar ℤ_[p]] (i : ℤ)

instance coeffQp : (coeff ℤ_[p] ℚ_[p] C).Scalar ℚ_[p] where
  inst i := (inferInstance : Module ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] C.E i))
  d_smul h := map_smul ((C.dLinear ℤ_[p] h).baseChange ℚ_[p])

lemma coeffQp_smul (a b : ℚ_[p]) (x : C.E i) :
    a • coeff.mk ℤ_[p] b x = coeff.mk ℤ_[p] (a * b) x :=
  TensorProduct.smul_tmul' _ _ _

theorem flatQp : Module.Flat ℤ_[p] ℚ_[p] :=
  IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])

private lemma toH_smul (a : ℚ_[p]) (z : ℚ_[p] ⊗[ℤ_[p]] C.H i) :
    coeff.toH ℤ_[p] ℚ_[p] C i (a • z) = a • coeff.toH ℤ_[p] ℚ_[p] C i z := by
  induction z with
  | add _ _ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]
  | tmul b x =>
      obtain ⟨x, hx, rfl⟩ := cl_surj x
      rw [TensorProduct.smul_tmul', smul_eq_mul, coeff.toH_tmul_cl _ hx, coeff.toH_tmul_cl _ hx,
        ← cl_smul _ (coeff.cycle_mk _ hx), coeffQp_smul]

/-- Cohomology base change with its linear structure over ℚp. -/
def qpEquiv :
    (ℚ_[p] ⊗[ℤ_[p]] C.H i) ≃ₗ[ℚ_[p]] (coeff ℤ_[p] ℚ_[p] C).H i :=
  have := flatQp p
  LinearEquiv.ofBijective
    ⟨(coeff.toH ℤ_[p] ℚ_[p] C i).toAddHom, toH_smul p C i⟩
    (coeff.toH_bijective ..)

lemma qpEquiv_tmul (a : ℚ_[p]) (x : C.H i) :
    qpEquiv p C i (a ⊗ₜ[ℤ_[p]] x) = (coeff.incl ℤ_[p] C a).H i x :=
  coeff.toH_tmul _ _

end Padic

variable (L : ℕ)

section General
variable {I : Type*} [Category* I]







attribute [local instance] ScalarF.int



end General

/-! ## Identifications on cohomology -/

variable {X : Cell (SchFT (Qpbar p))} {i : ℤ}











end OAI.NumberTheory.Transcendence.Deep.LDR.Reassoc
