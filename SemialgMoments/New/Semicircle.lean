module

public import SemialgMoments.New.Conseq3
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The semicircle law, not just its moment sequence

`semicircle_not_moment` says that the sequence `semicircleMoment` — Catalan numbers at the even
indices, zero at the odd ones — is not the moment sequence of a semialgebraic pair.  It says
nothing about the semicircle *law* itself, because nothing connected that sequence to the density
`√(4 - x²)/(2π)` on `[-2, 2]`.

This file makes the connection: `moment_eq` computes `∫_{-2}^{2} xᵐ √(4 - x²)/(2π) dx` and finds
`semicircleMoment m`.  `semicircle_density_not_moment` is then the statement about the law.

The computation is the classical one.  Substituting `x = 2 sin θ` turns the integral into
`2^{m+2} ∫_{-π/2}^{π/2} sinᵐ θ cos²θ dθ`, and on `[-π/2, π/2]` the reduction formula for `∫ sinⁿ`
has vanishing boundary terms, so `J n := ∫_{-π/2}^{π/2} sinⁿ` satisfies `J (n+2) = (n+1)/(n+2) · J n`
exactly.  The rest is the identity `4^k ∏_{i<k} (2i+1)/(2i+2) = C(2k, k)`.
-/

open Real intervalIntegral MeasureTheory Finset

@[expose] public section
noncomputable section

namespace SemialgMoments.Semicircle

/-- The semicircle density on `[-2, 2]`. -/
def density (x : ℝ) : ℝ := Real.sqrt (4 - x ^ 2) / (2 * π)

/-! ## The sine integrals on `[-π/2, π/2]` -/

/-- `J n = ∫_{-π/2}^{π/2} sinⁿ`. -/
def J (n : ℕ) : ℝ := ∫ x in (-(π / 2))..(π / 2), Real.sin x ^ n

theorem J_zero : J 0 = π := by
  simp [J]

/-- On `[-π/2, π/2]` the boundary terms of the reduction formula vanish. -/
theorem J_rec (n : ℕ) : J (n + 2) = (n + 1) / (n + 2) * J n := by
  rw [J, J, integral_sin_pow]
  simp [Real.cos_pi_div_two]

theorem J_even (k : ℕ) :
    J (2 * k) = π * ∏ i ∈ range k, ((2 * (i : ℝ) + 1) / (2 * i + 2)) := by
  induction k with
  | zero => simpa using J_zero
  | succ k ih =>
      have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [h2, J_rec, ih, prod_range_succ]
      push_cast
      ring

/-- `4^k ∏_{i<k} (2i+1)/(2i+2) = C(2k, k)`. -/
theorem four_pow_mul_prod (k : ℕ) :
    (4 : ℝ) ^ k * ∏ i ∈ range k, ((2 * (i : ℝ) + 1) / (2 * i + 2)) = (Nat.centralBinom k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hcb : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ)
          = 2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ k)
      rw [prod_range_succ, pow_succ]
      have key : (4 : ℝ) ^ k * 4 * ((∏ i ∈ range k, ((2 * (i : ℝ) + 1) / (2 * i + 2))) *
          ((2 * (k : ℝ) + 1) / (2 * k + 2)))
          = ((4 : ℝ) ^ k * ∏ i ∈ range k, ((2 * (i : ℝ) + 1) / (2 * i + 2))) *
            (4 * ((2 * (k : ℝ) + 1) / (2 * k + 2))) := by ring
      rw [key, ih, show (2 : ℝ) * k + 2 = 2 * ((k : ℝ) + 1) by ring]
      field_simp
      linarith [hcb]

/-- `sin` to an odd power integrates to zero over a symmetric interval. -/
theorem J_odd (k : ℕ) : J (2 * k + 1) = 0 := by
  set f : ℝ → ℝ := fun x => Real.sin x ^ (2 * k + 1) with hf
  have hodd : ∀ x : ℝ, f (-x) = -f x := fun x => by
    show Real.sin (-x) ^ (2 * k + 1) = -(Real.sin x ^ (2 * k + 1))
    rw [Real.sin_neg, Odd.neg_pow ⟨k, by ring⟩]
  have h1 : (∫ x in (-(π / 2))..(π / 2), f (-x)) = ∫ x in (-(π / 2))..(π / 2), f x := by
    rw [intervalIntegral.integral_comp_neg f]
    norm_num
  rw [intervalIntegral.integral_congr (g := fun x => -f x) (fun x _ => hodd x),
    intervalIntegral.integral_neg] at h1
  have : (∫ x in (-(π / 2))..(π / 2), f x) = 0 := by linarith
  exact this

/-! ## The change of variables `x = 2 sin θ` -/

theorem integral_pow_sqrt (m : ℕ) :
    ∫ x in (-2 : ℝ)..2, x ^ m * Real.sqrt (4 - x ^ 2)
      = 2 ^ (m + 2) * ∫ θ in (-(π / 2))..(π / 2), Real.sin θ ^ m * Real.cos θ ^ 2 := by
  have hpi : -(π / 2) ≤ π / 2 := by linarith [Real.pi_pos]
  have hderiv : ∀ θ ∈ Set.uIcc (-(π / 2)) (π / 2),
      HasDerivAt (fun t => 2 * Real.sin t) (2 * Real.cos θ) θ := fun θ _ => by
    simpa using (Real.hasDerivAt_sin θ).const_mul (2 : ℝ)
  have hcont' : ContinuousOn (fun θ => 2 * Real.cos θ) (Set.uIcc (-(π / 2)) (π / 2)) := by
    fun_prop
  have hg : Continuous fun u : ℝ => u ^ m * Real.sqrt (4 - u ^ 2) := by fun_prop
  have hsub := intervalIntegral.integral_comp_smul_deriv hderiv hcont' hg
  simp only [Function.comp_def, smul_eq_mul] at hsub
  rw [show (2 : ℝ) * Real.sin (-(π / 2)) = -2 by simp,
    show (2 : ℝ) * Real.sin (π / 2) = 2 by simp] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le hpi] at hθ
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
  have hsq : (4 : ℝ) - (2 * Real.sin θ) ^ 2 = (2 * Real.cos θ) ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [this]
  show (2 : ℝ) * Real.cos θ * ((2 * Real.sin θ) ^ m * Real.sqrt (4 - (2 * Real.sin θ) ^ 2))
    = 2 ^ (m + 2) * (Real.sin θ ^ m * Real.cos θ ^ 2)
  rw [hsq, Real.sqrt_sq (by linarith), mul_pow, pow_add]
  ring

theorem integral_sin_pow_mul_cos_sq (m : ℕ) :
    (∫ θ in (-(π / 2))..(π / 2), Real.sin θ ^ m * Real.cos θ ^ 2) = J m - J (m + 2) := by
  have h1 : IntervalIntegrable (fun θ => Real.sin θ ^ m) volume (-(π / 2)) (π / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h2 : IntervalIntegrable (fun θ => Real.sin θ ^ (m + 2)) volume (-(π / 2)) (π / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [J, J, ← intervalIntegral.integral_sub h1 h2]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hs := Real.sin_sq_add_cos_sq θ
  show Real.sin θ ^ m * Real.cos θ ^ 2 = Real.sin θ ^ m - Real.sin θ ^ (m + 2)
  rw [show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith, pow_add]
  ring

/-! ## The moments -/

theorem moment_even (k : ℕ) :
    (∫ x in (-2 : ℝ)..2, x ^ (2 * k) * density x) = catalan k := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  set P := ∏ i ∈ range k, ((2 * (i : ℝ) + 1) / (2 * i + 2)) with hP
  have hcb : (4 : ℝ) ^ k * P = (Nat.centralBinom k : ℝ) := four_pow_mul_prod k
  have hcat : ((k : ℝ) + 1) * (catalan k : ℝ) = (Nat.centralBinom k : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (succ_mul_catalan_eq_centralBinom k)
  have h1 : (∫ x in (-2 : ℝ)..2, x ^ (2 * k) * density x)
      = (∫ x in (-2 : ℝ)..2, x ^ (2 * k) * Real.sqrt (4 - x ^ 2)) / (2 * π) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x _ => ?_
    show x ^ (2 * k) * density x = x ^ (2 * k) * Real.sqrt (4 - x ^ 2) / (2 * π)
    rw [density]
    ring
  have hJ2 : J (2 * k + 2) = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * J (2 * k) := by
    have h := J_rec (2 * k)
    push_cast at h
    exact h
  have h3 : J (2 * k) - J (2 * k + 2) = π * P / (2 * (k : ℝ) + 2) := by
    rw [hJ2, J_even, ← hP]
    have h2 : (2 : ℝ) * k + 2 ≠ 0 := by positivity
    field_simp
    ring
  have h4 : (2 : ℝ) ^ (2 * k + 2) = 4 * 4 ^ k := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [h1, integral_pow_sqrt, integral_sin_pow_mul_cos_sq, h3, h4]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hstep : 4 * (4 : ℝ) ^ k * (π * P / (2 * (k : ℝ) + 2)) / (2 * π)
      = ((4 : ℝ) ^ k * P) / ((k : ℝ) + 1) := by
    rw [show (2 : ℝ) * k + 2 = 2 * ((k : ℝ) + 1) by ring]
    field_simp
    ring
  rw [hstep, hcb, div_eq_iff hk1, ← hcat]
  ring

theorem moment_odd (k : ℕ) : (∫ x in (-2 : ℝ)..2, x ^ (2 * k + 1) * density x) = 0 := by
  set f : ℝ → ℝ := fun x => x ^ (2 * k + 1) * density x with hf
  have hodd : ∀ x : ℝ, f (-x) = -f x := fun x => by
    have hn : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) :=
      Odd.neg_pow ⟨k, by ring⟩ x
    show (-x) ^ (2 * k + 1) * density (-x) = -(x ^ (2 * k + 1) * density x)
    rw [hn, density, density, neg_sq]
    ring
  have h1 : (∫ x in (-2 : ℝ)..2, f (-x)) = ∫ x in (-2 : ℝ)..2, f x := by
    rw [intervalIntegral.integral_comp_neg f]
    norm_num
  rw [intervalIntegral.integral_congr (g := fun x => -f x) (fun x _ => hodd x),
    intervalIntegral.integral_neg] at h1
  linarith

/-- **The moments of the semicircle law.**  `∫_{-2}^{2} xᵐ √(4 - x²)/(2π) dx = semicircleMoment m`:
the Catalan number `Cat_{m/2}` for even `m`, zero for odd `m`. -/
theorem moment_eq (m : ℕ) :
    ((∫ x in (-2 : ℝ)..2, x ^ m * density x : ℝ) : ℂ) = semicircleMoment m := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [show k + k = 2 * k by ring, moment_even, semicircleMoment]
    simp
  · subst hk
    rw [moment_odd, semicircleMoment]
    simp [Nat.two_dvd_ne_zero.2 (by omega : (2 * k + 1) % 2 = 1)]

/-- **The semicircle law is not the moment sequence of a semialgebraic pair** — the statement
about the density, not merely about the Catalan sequence. -/
theorem semicircle_density_not_moment :
    ¬ ∃ P : SemialgPair, ∀ m, P.moment m
      = ((∫ x in (-2 : ℝ)..2, x ^ m * density x : ℝ) : ℂ) := by
  rintro ⟨P, hP⟩
  exact semicircle_not_moment ⟨P, fun m => (hP m).trans (moment_eq m)⟩

end SemialgMoments.Semicircle
