module

public import SemialgMoments.New.LaurentFactor
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# The constant coefficient of the factor `U`

For `z^r - t A(z) = U(z) V(z)` (`U` monic), the roots of `U` (in an algebraic closure of `ℂ((t))`)
are roots of `z^r - t A(z)`. Hence `U(0)` is algebraic over `ℂ[t]` (`coeff_zero_isAlgebraic`) and,
if `deg A > r`, integral over `ℂ[t⁻¹]`, so that `U(0) ≠ c t` for `c ≠ 0` (`coeff_zero_ne`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Laurent

open PowerSeries

/-- If all roots of the monic `U` are in `T`, then so is `U(0)`. -/
theorem coeff_zero_mem {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {R : Type*} [CommRing R]
    [Algebra R Ω] (T : Subalgebra R Ω) {B : Type*} [CommRing B] (ι : B →+* Ω) {U : Polynomial B}
    (hU : U.Monic) (h : ∀ x ∈ (U.map ι).roots, x ∈ T) : ι (U.coeff 0) ∈ T := by
  rw [← Polynomial.coeff_map, (IsAlgClosed.splits (U.map ι)).coeff_zero_eq_prod_roots_of_monic
    (hU.map ι)]
  exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (Subalgebra.multiset_prod_mem _ h)

theorem eval_eq_zero_of_dvd {Ω : Type*} [Field Ω] {B : Type*} [CommRing B] (ι : B →+* Ω)
    {U W : Polynomial B} (hUW : U ∣ W) {x : Ω} (hx : x ∈ (U.map ι).roots) :
    (W.map ι).eval x = 0 := by
  obtain ⟨V, rfl⟩ := hUW
  rw [Polynomial.map_mul, Polynomial.eval_mul, (Polynomial.mem_roots'.1 hx).2, zero_mul]

local notation "K" => LaurentSeries ℂ
local notation "Ω" => AlgebraicClosure (LaurentSeries ℂ)

/-- `ℂ⟦t⟧ → Ω`. -/
def ιΩ : ℂ⟦X⟧ →+* Ω := (algebraMap K Ω).comp (algebraMap ℂ⟦X⟧ K)

theorem ιΩ_injective : Function.Injective ιΩ :=
  (algebraMap K Ω).injective.comp HahnSeries.ofPowerSeries_injective

/-- `z^r - t A(z)` over `ℂ[t]`. -/
def kernelPoly₀ (r : ℕ) (A : Polynomial ℂ) : Polynomial (Polynomial ℂ) :=
  Polynomial.X ^ r - Polynomial.C Polynomial.X * A.map Polynomial.C

theorem kernelPoly₀_ne_zero (r : ℕ) (A : Polynomial ℂ) : kernelPoly₀ r A ≠ 0 := by
  intro h
  have := congrArg (fun p => (p.coeff r).eval 0) h
  simp [kernelPoly₀, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at this

theorem map_kernelPoly₀ (r : ℕ) (A : Polynomial ℂ) :
    (kernelPoly₀ r A).map (algebraMap (Polynomial ℂ) ℂ⟦X⟧) = kernelPoly r A := by
  have e1 : algebraMap (Polynomial ℂ) ℂ⟦X⟧ Polynomial.X = X := by
    rw [algebraMap_apply']; simp
  have e2 : (algebraMap (Polynomial ℂ) ℂ⟦X⟧).comp Polynomial.C = C (R := ℂ) := by
    ext a : 1; rw [RingHom.comp_apply, algebraMap_apply']; simp
  rw [kernelPoly₀, kernelPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, e1, e2]

/-- `U(0)` is algebraic over `ℂ[t]`. -/
theorem coeff_zero_isAlgebraic {r : ℕ} {A : Polynomial ℂ} {U : Polynomial ℂ⟦X⟧} (hU : U.Monic)
    (hUW : U ∣ kernelPoly r A) : IsAlgebraic (Polynomial ℂ) (U.coeff 0) := by
  let _ : Algebra (Polynomial ℂ) Ω := (ιΩ.comp (algebraMap (Polynomial ℂ) ℂ⟦X⟧)).toAlgebra
  let ιA : ℂ⟦X⟧ →ₐ[Polynomial ℂ] Ω := { ιΩ with commutes' := fun _ => rfl }
  refine (isAlgebraic_algHom_iff ιA ιΩ_injective).1 ?_
  have h := coeff_zero_mem (Subalgebra.algebraicClosure (Polynomial ℂ) Ω) ιΩ hU fun x hx => by
    refine ⟨kernelPoly₀ r A, kernelPoly₀_ne_zero r A, ?_⟩
    have h1 := eval_eq_zero_of_dvd ιΩ hUW hx
    rw [← map_kernelPoly₀, Polynomial.map_map, Polynomial.eval_map] at h1
    rw [Polynomial.aeval_def]; exact h1
  exact h

/-! ## Integrality over `ℂ[t⁻¹]` -/

/-- `t ∈ ℂ((t))`. -/
def xK : K := HahnSeries.single 1 1

/-- `t⁻¹ ∈ ℂ((t))`. -/
def yK : K := HahnSeries.single (-1) 1

theorem yK_mul_xK : yK * xK = 1 := by
  rw [yK, xK, HahnSeries.single_mul_single]; simp

theorem algK (a : ℂ) : algebraMap ℂ K a = HahnSeries.single 0 a := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]; rfl

/-- `ℂ[t⁻¹] ⊆ ℂ((t))`. -/
def S : Subalgebra ℂ K := (Polynomial.aeval (R := ℂ) yK).range

theorem S_coeff (f : Polynomial ℂ) {n : ℤ} (hn : 0 < n) : (Polynomial.aeval yK f).coeff n = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq, add_zero]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, yK, HahnSeries.single_pow, one_pow, algK,
      HahnSeries.single_mul_single, HahnSeries.coeff_single_of_ne]
    simp; omega

theorem mem_S_coeff {s : K} (hs : s ∈ S) {n : ℤ} (hn : 0 < n) : s.coeff n = 0 := by
  obtain ⟨f, rfl⟩ := hs; exact S_coeff f hn

/-- `t` is not integral over `ℂ[t⁻¹]`. -/
theorem xK_not_isIntegral : ¬ IsIntegral S xK := by
  rintro ⟨p, hmon, hp⟩
  set n := p.natDegree
  have h := congrArg (fun k : K => k.coeff (n : ℤ)) hp
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, HahnSeries.coeff_add,
    HahnSeries.coeff_sum, Finset.sum_eq_zero, zero_add, hmon.coeff_natDegree, map_one, one_mul,
    xK, HahnSeries.single_pow, one_pow] at h
  · simp [n] at h
  · intro i hi
    have hi : i < n := Finset.mem_range.1 hi
    rw [xK, HahnSeries.single_pow, one_pow, show (n : ℤ) = ((n : ℤ) - i) + (i • (1 : ℤ)) by
      simp, HahnSeries.coeff_mul_single_add, mul_one]
    exact mem_S_coeff (p.coeff i).2 (by omega)

/-- The polynomial `t⁻¹ z^r - A(z)` over `ℂ[t⁻¹]`. -/
def kernelPolyS (r : ℕ) (A : Polynomial ℂ) : Polynomial (Polynomial ℂ) :=
  Polynomial.C Polynomial.X * Polynomial.X ^ r - A.map Polynomial.C

theorem ιΩ_C (a : ℂ) : ιΩ (C a) = algebraMap K Ω (HahnSeries.C a) := by
  simp [ιΩ, HahnSeries.ofPowerSeries_C]

theorem ιΩ_X : ιΩ X = algebraMap K Ω xK := by
  simp [ιΩ, HahnSeries.ofPowerSeries_X, xK]

theorem isIntegral_of_unit_lc {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (p : Polynomial R) (hu : IsUnit p.leadingCoeff) {x : B} (hp : Polynomial.aeval x p = 0) :
    IsIntegral R x := by
  have h5 : IsIntegral R (p.leadingCoeff • x) := isIntegral_leadingCoeff_smul p x hp
  have h6 := h5.smul ((hu.unit⁻¹ : Rˣ) : R)
  rwa [smul_smul, hu.val_inv_mul, one_smul] at h6

/-- If `deg A > r`, the roots of `z^r - t A(z)` are integral over `ℂ[t⁻¹]`. -/
theorem isIntegral_root {r : ℕ} {A : Polynomial ℂ} (hd : r < A.natDegree) {x : Ω}
    (hx : ((kernelPoly r A).map ιΩ).eval x = 0) : IsIntegral S x := by
  set rr : Polynomial ℂ →+* S := (Polynomial.aeval (R := ℂ) yK).rangeRestrict.toRingHom
  set p := (kernelPolyS r A).map rr
  have h1 : (algebraMap (↥S) Ω).comp rr = (algebraMap K Ω).comp (Polynomial.aeval (R := ℂ) yK).toRingHom := by
    exact RingHom.ext fun _ => rfl
  have hp : Polynomial.aeval x p = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, h1]
    have h2 : Polynomial.eval₂ ((algebraMap K Ω).comp (Polynomial.aeval (R := ℂ) yK).toRingHom) x
        (kernelPolyS r A) = algebraMap K Ω yK * ((kernelPoly r A).map ιΩ).eval x := by
      have h3 : ((algebraMap K Ω).comp (Polynomial.aeval (R := ℂ) yK).toRingHom).comp Polynomial.C =
          ιΩ.comp C := by
        ext a; simp [ιΩ_C, algK]
      simp only [kernelPolyS, kernelPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_map, h3,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, Polynomial.map_map, ιΩ_X]
      have h4 : algebraMap K Ω yK * algebraMap K Ω xK = 1 := by rw [← map_mul, yK_mul_xK, map_one]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Polynomial.aeval_X]
      linear_combination (Polynomial.eval₂ (ιΩ.comp C) x A) * h4
    rw [h2, hx, mul_zero]
  -- the leading coefficient
  have hdeg : (A.map Polynomial.C).natDegree = A.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective _
  have hlt : (Polynomial.C Polynomial.X * Polynomial.X ^ r : Polynomial (Polynomial ℂ)).degree <
      (A.map Polynomial.C).degree := by
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    rw [Polynomial.degree_eq_natDegree (fun h => by rw [h, Polynomial.natDegree_zero] at hdeg; omega),
      hdeg]
    exact_mod_cast hd
  have hlc : (kernelPolyS r A).leadingCoeff = -Polynomial.C A.leadingCoeff := by
    rw [kernelPolyS, sub_eq_neg_add, Polynomial.leadingCoeff_add_of_degree_lt' ?_,
      Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_map_of_injective Polynomial.C_injective]
    rwa [Polynomial.degree_neg]
  have hA : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (fun h => by simp [h] at hd)
  have hu : rr (-Polynomial.C A.leadingCoeff) = algebraMap ℂ S (-A.leadingCoeff) := by
    apply Subtype.ext
    change Polynomial.aeval yK (-Polynomial.C A.leadingCoeff) = algebraMap ℂ K (-A.leadingCoeff)
    rw [map_neg, Polynomial.aeval_C, map_neg]
  have hunit : IsUnit (algebraMap ℂ S (-A.leadingCoeff)) :=
    (IsUnit.mk0 _ (neg_ne_zero.2 hA)).map _
  have hplc : p.leadingCoeff = algebraMap ℂ S (-A.leadingCoeff) := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero, hlc, hu]
    rw [hlc, hu]; exact hunit.ne_zero
  exact isIntegral_of_unit_lc p (hplc ▸ hunit) hp

/-- If `deg A > r` and `U ∣ z^r - t A(z)` is monic, then `U(0) ≠ c t` for every `c ≠ 0`. -/
theorem coeff_zero_ne {r : ℕ} {A : Polynomial ℂ} (hd : r < A.natDegree) {U : Polynomial ℂ⟦X⟧}
    (hU : U.Monic) (hUW : U ∣ kernelPoly r A) {c : ℂ} (hc : c ≠ 0) : U.coeff 0 ≠ C c * X := by
  intro h
  have h1 : IsIntegral S (ιΩ (U.coeff 0)) := by
    rw [← Polynomial.coeff_map, (IsAlgClosed.splits (U.map ιΩ)).coeff_zero_eq_prod_roots_of_monic
      (hU.map ιΩ)]
    refine IsIntegral.mul (IsIntegral.pow isIntegral_one.neg _) ?_
    · refine (Multiset.prod_induction (IsIntegral S) _ (fun _ _ => IsIntegral.mul) isIntegral_one ?_)
      exact fun x hx => isIntegral_root hd (eval_eq_zero_of_dvd ιΩ hUW hx)
  rw [h, map_mul, ιΩ_C, ιΩ_X, ← map_mul] at h1
  let e : K →ₐ[S] Ω := { algebraMap K Ω with commutes' := fun _ => rfl }
  have h2 : IsIntegral S (HahnSeries.C c * xK) :=
    (isIntegral_algHom_iff e (algebraMap K Ω).injective).1 h1
  have h3 := h2.mul (isIntegral_algebraMap (R := S) (A := K) (x := algebraMap ℂ S c⁻¹))
  have h4 : HahnSeries.C c * xK * algebraMap S K (algebraMap ℂ S c⁻¹) = xK := by
    rw [← IsScalarTower.algebraMap_apply, algK, ← HahnSeries.C_apply, mul_comm, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [h4] at h3
  exact xK_not_isIntegral h3

end SemialgMoments.Laurent
