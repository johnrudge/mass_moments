module

public import Problem26.Main

/-!
# Sanity checks

1. The statement has content: `X 0 ∈ ℂ[x₀]` is a nonzero polynomial whose first moment is `1/2 ≠ 0`,
   and `0` satisfies the hypothesis. So `Problem26` is a genuine (non-vacuous) statement.
2. The period ring is not degenerate: `π ∈ KZ.periodRing` (proved in `Problem26.KZPeriods` without
   OAI) while `(2πi)⁻¹ ∉ KZ.periodRing` (OAI).
3. `R_KZ n` is a faithful reformulation of Problem 26 for `n` variables: the conclusion of `R_KZ n`
   is false (item 2), so `R_KZ n ↔ "no non-constant ℚ̄ counterexample in n variables"`, and
   `R_KZ n ↔ Cube n` (`Problem26.R_KZ_iff_cube`).

This file is not used in the main proof.
-/

open MeasureTheory MvPolynomial

public section

namespace Problem26.Sanity

theorem integral_X0 :
    ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, MvPolynomial.eval (fun i => (x i : ℂ)) (X 0) = 1 / 2 := by
  rw [Qbar.integral_eval_eq_cubeIntC,
    Qbar.cubeIntC_eq_sum_of_subset _ (T := {Finsupp.single 0 1}) support_X.le,
    Finset.sum_singleton]
  norm_num

theorem X0_ne_zero : (X 0 : MvPolynomial (Fin 1) ℂ) ≠ 0 := X_ne_zero 0

/-- The first moment of `X 0` is nonzero, so `X 0` does not satisfy the hypothesis. -/
theorem not_momentsVanish_X0 : ¬ MomentsVanish (X 0 : MvPolynomial (Fin 1) ℂ) := by
  intro h
  have h1 := h 1 le_rfl
  simp only [pow_one] at h1
  rw [integral_X0] at h1
  norm_num at h1

/-- `0` satisfies the hypothesis (the hypothesis is satisfiable). -/
theorem momentsVanish_zero (n : ℕ) : MomentsVanish (0 : MvPolynomial (Fin n) ℂ) := by
  intro m hm
  simp [zero_pow (by omega : m ≠ 0)]

/-- `Problem26` restricted to `X 0` is a true, non-vacuous instance (hypothesis false, conclusion
false). -/
example : ¬ ((∀ m : ℕ, 1 ≤ m →
    ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, (MvPolynomial.eval (fun i => (x i : ℂ)) (X 0)) ^ m = 0) ∨
    (X 0 : MvPolynomial (Fin 1) ℂ) = 0) := by
  rintro (h | h)
  · exact not_momentsVanish_X0 h
  · exact X0_ne_zero h

/-- The period ring contains `π` ... -/
theorem pi_mem : (Real.pi : ℂ) ∈ KZ.periodRing := KZ.pi_mem_periodRing

/-- ... but not `1/(2πi)`: the conclusion of `R_KZ n` is false. -/
theorem conclusion_false : ((2 * Real.pi * Complex.I : ℂ))⁻¹ ∉ KZ.periodRing :=
  inv_two_pi_I_not_mem

/-- Hence `R_KZ n` is equivalent to Problem 26 for `n`. -/
theorem R_KZ_iff (n : ℕ) : R_KZ n ↔ Cube n := R_KZ_iff_cube n

end Problem26.Sanity

end

#print axioms Problem26.Sanity.integral_X0
#print axioms Problem26.Sanity.not_momentsVanish_X0
#print axioms Problem26.Sanity.conclusion_false
#print axioms Problem26.Sanity.R_KZ_iff
