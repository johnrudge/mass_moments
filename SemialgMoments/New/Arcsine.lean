module

public import SemialgMoments.New.Semicircle

/-!
# The arcsine law, not just its moment sequence

`arcsine_not_moment` is about the sequence `CT((z + z⁻¹)^m)` of constant terms.  This file
identifies that sequence with the moments of the arcsine law — the law of `2 cos θ` for `θ`
uniform on `[0, π]`, which is the arcsine distribution on `[-2, 2]` — and restates the
conclusion for the law.

Taking the law in this form rather than through its density `1/(π√(4 - x²))` avoids an improper
integral: the density blows up at the endpoints, while `θ ↦ 2 cos θ` is perfectly smooth.  The
two descriptions are the same measure.
-/

open Real intervalIntegral MeasureTheory Finset LaurentPolynomial

@[expose] public section
noncomputable section

namespace SemialgMoments.Arcsine

/-- The `m`-th moment of the arcsine law on `[-2, 2]`: the law of `2 cos θ`, `θ` uniform on
`[0, π]`. -/
def moment (m : ℕ) : ℝ := (1 / π) * ∫ θ in (0 : ℝ)..π, (2 * Real.cos θ) ^ m

/-! ## Reduction to the sine integrals -/

theorem integral_cos_pow_eq (n : ℕ) :
    (∫ θ in (0 : ℝ)..π, Real.cos θ ^ n) = Semicircle.J n := by
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => (Real.sin x ^ n : ℝ)) (π / 2)
    (a := 0) (b := π)
  rw [Semicircle.J]
  rw [show π / 2 - π = -(π / 2) by ring, show π / 2 - 0 = π / 2 by ring] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  show Real.cos θ ^ n = Real.sin (π / 2 - θ) ^ n
  rw [Real.sin_pi_div_two_sub]

theorem moment_eq_J (m : ℕ) : moment m = (1 / π) * 2 ^ m * Semicircle.J m := by
  have h : (∫ θ in (0 : ℝ)..π, (2 * Real.cos θ) ^ m)
      = 2 ^ m * ∫ θ in (0 : ℝ)..π, Real.cos θ ^ m := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    show (2 * Real.cos θ) ^ m = 2 ^ m * Real.cos θ ^ m
    rw [mul_pow]
  rw [moment, h, integral_cos_pow_eq, mul_assoc]

theorem moment_even (k : ℕ) : moment (2 * k) = (Nat.centralBinom k : ℝ) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [moment_eq_J, Semicircle.J_even, ← Semicircle.four_pow_mul_prod k,
    show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
  field_simp

theorem moment_odd (k : ℕ) : moment (2 * k + 1) = 0 := by
  rw [moment_eq_J, Semicircle.J_odd, mul_zero]

/-! ## The constant term of `(z + z⁻¹)^m` -/

theorem laurent_coeff (m : ℕ) :
    ((T 1 + T (-1) : LaurentPolynomial ℂ) ^ m).coeff 0
      = if 2 ∣ m then (Nat.centralBinom (m / 2) : ℂ) else 0 := by
  classical
  have hterm : ∀ k ∈ range (m + 1),
      ((T 1 : LaurentPolynomial ℂ) ^ k * T (-1) ^ (m - k) *
        (m.choose k : LaurentPolynomial ℂ)).coeff 0
        = if (2 * k : ℤ) = m then (m.choose k : ℂ) else 0 := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [T_pow, T_pow, ← T_add,
      show ((k : ℤ) * 1 + ((m - k : ℕ) : ℤ) * (-1)) = 2 * k - m by
        push_cast [Nat.cast_sub hkm]; ring,
      show ((m.choose k : LaurentPolynomial ℂ)) = LaurentPolynomial.C (m.choose k : ℂ) by simp,
      mul_comm, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single]
    rw [Finsupp.single_apply]
    simp only [sub_eq_zero]
    try rw [eq_comm]
  have hsum : ∀ f : ℕ → LaurentPolynomial ℂ,
      (∑ k ∈ range (m + 1), f k).coeff 0 = ∑ k ∈ range (m + 1), (f k).coeff 0 := fun f => by
    simp [AddMonoidAlgebra.coeff_sum, Finset.sum_apply]
  rw [add_pow, hsum, sum_congr rfl hterm]
  rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hm : m = 2 * j := by omega
    subst hm
    rw [if_pos ⟨j, rfl⟩, Nat.mul_div_cancel_left _ two_pos, Nat.centralBinom]
    rw [sum_eq_single j]
    · rw [if_pos (by push_cast; ring)]
    · intro b _ hbj
      refine if_neg fun hb => hbj ?_
      have : (2 : ℤ) * b = 2 * j := by exact_mod_cast hb
      omega
    · intro hj'
      exact absurd (mem_range.2 (by omega)) hj'
  · rw [if_neg (by omega)]
    refine sum_eq_zero fun k _ => if_neg fun hk => ?_
    have : (2 : ℤ) * k = m := hk
    omega

/-- **The moments of the arcsine law.** -/
theorem moment_eq (m : ℕ) :
    ((moment m : ℝ) : ℂ) = ((T 1 + T (-1) : LaurentPolynomial ℂ) ^ m).coeff 0 := by
  rw [laurent_coeff]
  rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hm : m = 2 * j := by omega
    subst hm
    rw [moment_even, if_pos ⟨j, rfl⟩, Nat.mul_div_cancel_left _ two_pos]
    push_cast
    ring
  · have hm : m = 2 * j + 1 := hj
    subst hm
    rw [moment_odd, if_neg (by omega)]
    simp

/-- **The arcsine law is not the moment sequence of a semialgebraic pair** — the statement about
the law, not merely about the sequence of constant terms. -/
theorem arcsine_law_not_moment :
    ¬ ∃ P : SemialgPair, ∀ m, P.moment m = ((moment m : ℝ) : ℂ) := by
  rintro ⟨P, hP⟩
  exact arcsine_not_moment ⟨P, fun m => (hP m).trans (moment_eq m)⟩

end SemialgMoments.Arcsine
