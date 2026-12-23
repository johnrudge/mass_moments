module

public import SemialgMoments.New.LaurentFactor
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Constant terms of powers of a Laurent polynomial: a logarithmic derivative identity

For `P = z^{-r} A(z)` and the factorisation `z^r - t A(z) = U(z) V(z)` of `LaurentFactor`,
`Σ_m CT(P^{m+1}) t^m · v = -v'`, where `v = V(0) ∈ ℂ⟦t⟧` (`ct_identity`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Laurent

open PowerSeries LaurentPolynomial

local notation "L" => LaurentPolynomial ℂ

theorem ct_C_mul_T (a : ℂ) (n : ℤ) :
    ((LaurentPolynomial.C a * T n : L)).coeff 0 = if n = 0 then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem ct_toLaurent (f : Polynomial ℂ) : (Polynomial.toLaurent f).coeff 0 = f.coeff 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, ← hp, ← hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow, ct_C_mul_T,
      Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]

/-- `z ↦ z⁻¹` from polynomials to Laurent polynomials. -/
def invL : Polynomial ℂ →+* L := Polynomial.eval₂RingHom LaurentPolynomial.C (T (-1))

theorem ct_invL (f : Polynomial ℂ) : (invL f).coeff 0 = f.coeff 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, ← hp, ← hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, invL, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, T_pow, ct_C_mul_T, Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]

/-- The constant term, coefficientwise. -/
def ct : PowerSeries L →+ ℂ⟦X⟧ where
  toFun F := mk fun n => (coeff n F).coeff 0
  map_zero' := by ext; simp
  map_add' F G := by ext; simp

theorem coeff_ct (F : PowerSeries L) (n : ℕ) : coeff n (ct F) = (coeff n F).coeff 0 := by
  simp [ct]

/-- `ℂ⟦t⟧[z] → L⟦t⟧`. -/
def Ψ : Polynomial ℂ⟦X⟧ →+* PowerSeries L :=
  Polynomial.eval₂RingHom (PowerSeries.map LaurentPolynomial.C) (PowerSeries.C (T 1))

/-- `ℂ⟦t⟧[z] → ℂ[z]⟦t⟧`. -/
def swap : Polynomial ℂ⟦X⟧ →+* PowerSeries (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (PowerSeries.map Polynomial.C) (PowerSeries.C Polynomial.X)

/-- `ℂ[z]⟦t⟧ → L⟦t⟧`. -/
def ιp : PowerSeries (Polynomial ℂ) →+* PowerSeries L := PowerSeries.map Polynomial.toLaurent

/-- `ℂ[w]⟦t⟧ → L⟦t⟧`, `w ↦ z⁻¹`. -/
def ιm : PowerSeries (Polynomial ℂ) →+* PowerSeries L := PowerSeries.map invL

theorem Ψ_eq : Ψ = ιp.comp swap := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [Ψ, swap, ιp, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    ext n; simp [Polynomial.toLaurent_C]
  · simp [Ψ, swap, ιp, Polynomial.toLaurent_X]

theorem ct_ιp (y : PowerSeries (Polynomial ℂ)) :
    ct (ιp y) = PowerSeries.map (Polynomial.constantCoeff) y := by
  ext n; rw [coeff_ct, ιp, coeff_map, coeff_map, ct_toLaurent]; rfl

theorem ct_ιm (y : PowerSeries (Polynomial ℂ)) :
    ct (ιm y) = PowerSeries.map (Polynomial.constantCoeff) y := by
  ext n; rw [coeff_ct, ιm, coeff_map, coeff_map, ct_invL]; rfl

theorem map_swap (p : Polynomial ℂ⟦X⟧) :
    PowerSeries.map (Polynomial.constantCoeff) (swap p) = p.coeff 0 := by
  have : (PowerSeries.map (Polynomial.constantCoeff (R := ℂ))).comp swap =
      Polynomial.constantCoeff := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [swap, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]
      ext n; simp
    · simp [swap]
  exact congrArg (fun φ => φ p) this

theorem constantCoeff_swap (p : Polynomial ℂ⟦X⟧) :
    constantCoeff (swap p) = p.map (constantCoeff (R := ℂ)) := by
  have : (constantCoeff (R := Polynomial ℂ)).comp swap =
      Polynomial.mapRingHom (constantCoeff (R := ℂ)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [swap, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    · simp [swap]
  exact congrArg (fun φ => φ p) this

theorem derivative_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (y : PowerSeries R) :
    d⁄dX (PowerSeries.map φ y) = PowerSeries.map φ (d⁄dX y) := by
  ext n; simp [coeff_derivative]

theorem Ψ_reflect (r : ℕ) (U : Polynomial ℂ⟦X⟧) (hU : U.natDegree ≤ r) :
    PowerSeries.C (T (-(r : ℤ))) * Ψ U = ιm (swap (Polynomial.reflect r U)) := by
  refine Polynomial.induction_with_natDegree_le (fun U => PowerSeries.C (T (-(r : ℤ))) * Ψ U =
    ιm (swap (Polynomial.reflect r U))) r (by simp) (fun n a _ hn => ?_)
    (fun f g _ _ hf hg => by rw [map_add, mul_add, hf, hg, Polynomial.reflect_add, map_add, map_add])
    U hU
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hn]
  simp only [Ψ, swap, ιm, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, PowerSeries.map_C]
  rw [← RingHom.comp_apply (PowerSeries.map invL), ← PowerSeries.map_comp]
  have h1 : invL.comp Polynomial.C = LaurentPolynomial.C := by
    ext a; simp [invL]
  have h2 : invL Polynomial.X = T (-1) := by simp [invL]
  rw [h1, h2, ← map_pow, ← map_pow, mul_left_comm, ← map_mul, T_pow, T_pow, ← T_add]
  congr 3
  push_cast [Nat.cast_sub hn]
  ring

theorem Ψ_kernelPoly (r : ℕ) (A : Polynomial ℂ) :
    Ψ (kernelPoly r A) = PowerSeries.C (T (r : ℤ)) *
      (1 - X * PowerSeries.C (T (-(r : ℤ)) * Polynomial.toLaurent A)) := by
  have h1 : Ψ (A.map (C (R := ℂ))) = PowerSeries.C (Polynomial.toLaurent A) := by
    induction A using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add, map_add]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.toLaurent_C_mul_X_pow]
      simp only [Ψ, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, PowerSeries.map_C]
      rw [← map_pow, T_pow, mul_one]
  have h2 : Ψ (Polynomial.C X) = X := by simp [Ψ]
  rw [kernelPoly, map_sub, map_mul, h1, h2, map_pow]
  simp only [Ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rw [← map_pow, T_pow, mul_sub, mul_one, mul_left_comm, ← map_mul, ← mul_assoc, ← T_add]
  simp

theorem one_sub_mul_mk (P : L) :
    (1 - X * PowerSeries.C P) * mk (fun m => P ^ m) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_mk, coeff_mk,
      coeff_one]
    simp [pow_succ']

/-- **The logarithmic derivative identity.** -/
theorem ct_identity (r : ℕ) (A : Polynomial ℂ) (U V : Polynomial ℂ⟦X⟧) (hU : U.Monic)
    (hUd : U.natDegree = r) (hUc : U.map (constantCoeff (R := ℂ)) = Polynomial.X ^ r)
    (hF : kernelPoly r A = U * V) (hV : V.map (constantCoeff (R := ℂ)) = 1) :
    (mk fun m => ((T (-(r : ℤ)) * Polynomial.toLaurent A) ^ (m + 1)).coeff 0) * V.coeff 0 =
      -d⁄dX (V.coeff 0) := by
  set P : L := T (-(r : ℤ)) * Polynomial.toLaurent A
  set Φ : PowerSeries L := 1 - X * PowerSeries.C P
  set sR := swap (Polynomial.reflect r U)
  set sV := swap V
  set N := ιm sR
  set Vt := ιp sV
  have hTT : PowerSeries.C (T (-(r : ℤ))) * PowerSeries.C (T (r : ℤ)) = (1 : PowerSeries L) := by
    rw [← map_mul, ← T_add]; simp
  have hΦ : Φ = N * Vt := by
    have h1 := congrArg (fun F => PowerSeries.C (T (-(r : ℤ))) * Ψ F) hF
    rw [Ψ_kernelPoly, ← mul_assoc, hTT, one_mul, map_mul Ψ U V, ← mul_assoc, Ψ_reflect r U hUd.le,
      Ψ_eq] at h1
    exact h1
  have hcR : constantCoeff sR = ((1 : (Polynomial ℂ)ˣ) : Polynomial ℂ) := by
    rw [constantCoeff_swap, ← Polynomial.reflect_map, hUc, Polynomial.reflect_monomial,
      Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, Units.val_one]
  have hcV : constantCoeff sV = ((1 : (Polynomial ℂ)ˣ) : Polynomial ℂ) := by
    rw [constantCoeff_swap, hV, Units.val_one]
  set iR := invOfUnit sR 1
  set iV := invOfUnit sV 1
  have hR1 : sR * iR = 1 := mul_invOfUnit _ _ hcR
  have hV1 : sV * iV = 1 := mul_invOfUnit _ _ hcV
  have hN1 : N * ιm iR = 1 := by rw [← map_mul, hR1, map_one]
  have hVt1 : Vt * ιp iV = 1 := by rw [← map_mul, hV1, map_one]
  have hY : mk (fun m => P ^ m) = ιm iR * ιp iV := by
    have h1 : Φ * mk (fun m => P ^ m) = 1 := one_sub_mul_mk P
    have h2 : Φ * (ιm iR * ιp iV) = 1 := by
      rw [hΦ]; linear_combination (Vt * ιp iV) * hN1 + hVt1
    calc mk (fun m => P ^ m) = (Φ * (ιm iR * ιp iV)) * mk (fun m => P ^ m) := by rw [h2, one_mul]
      _ = (ιm iR * ιp iV) * (Φ * mk (fun m => P ^ m)) := by ring
      _ = ιm iR * ιp iV := by rw [h1, mul_one]
  have hD : d⁄dX Φ = -PowerSeries.C P := by
    simp [Φ, Derivation.leibniz]
  have hDΦ : d⁄dX Φ = N * d⁄dX Vt + Vt * d⁄dX N := by
    rw [hΦ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have key : -(PowerSeries.C P * mk (fun m => P ^ m)) =
      d⁄dX N * ιm iR + d⁄dX Vt * ιp iV := by
    rw [← neg_mul, ← hD, hDΦ, hY]
    linear_combination (d⁄dX Vt * ιp iV) * hN1 + (d⁄dX N * ιm iR) * hVt1
  have h1 : ct (PowerSeries.C P * mk (fun m => P ^ m)) = mk fun m => (P ^ (m + 1)).coeff 0 := by
    ext n; rw [coeff_ct, coeff_C_mul, coeff_mk, coeff_mk, pow_succ']
  have h2 : ct (d⁄dX N * ιm iR) = 0 := by
    rw [show d⁄dX N = ιm (d⁄dX sR) from derivative_map _ _, ← map_mul, ct_ιm, map_mul,
      ← derivative_map, map_swap]
    have : (Polynomial.reflect r U).coeff 0 = 1 := by
      rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, ← hUd,
        hU.coeff_natDegree]
    rw [this]; simp
  have h3 : ct (d⁄dX Vt * ιp iV) = d⁄dX (V.coeff 0) * PowerSeries.map Polynomial.constantCoeff iV := by
    rw [show d⁄dX Vt = ιp (d⁄dX sV) from derivative_map _ _, ← map_mul, ct_ιp, map_mul,
      ← derivative_map, map_swap]
  have h4 : V.coeff 0 * PowerSeries.map Polynomial.constantCoeff iV = 1 := by
    rw [← map_swap, ← map_mul, hV1, map_one]
  have h5 := congrArg ct key
  rw [map_neg, h1, map_add, h2, h3, zero_add] at h5
  linear_combination (-(V.coeff 0)) * h5 - d⁄dX (V.coeff 0) * h4

end SemialgMoments.Laurent

end
