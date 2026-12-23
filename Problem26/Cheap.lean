module

public import Problem26.Claims
public import Problem26.QbarReduction

/-!
# Short proofs about the top-level statements (Mathlib only)

* `qbarReduction : QbarReduction` (from `Problem26.QbarReduction`; paper, Proposition 3.1);
* `R_KZ_zero : R_KZ 0`;
* the constant case: `MomentsVanish (C c) → c = 0`;
* `R_KZ_of_cube : Cube n → R_KZ n` and `cube_of_noQbarCounterexample`.
-/

open MeasureTheory MvPolynomial

@[expose] public section

namespace Problem26

theorem volume_unitCube (n : ℕ) : volume (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]
  simp

theorem integral_const_unitCube {n : ℕ} (c : ℂ) :
    ∫ _x in Set.Icc (0 : Fin n → ℝ) 1, c = c := by
  rw [setIntegral_const, measureReal_def, volume_unitCube]
  simp

/-- The first moment of a constant `C c` is `c`; so a constant with vanishing moments is `0`. -/
theorem eq_zero_of_momentsVanish_C {n : ℕ} {c : ℂ}
    (h : MomentsVanish (C c : MvPolynomial (Fin n) ℂ)) : c = 0 := by
  have h1 := h 1 le_rfl
  simp only [eval_C, pow_one] at h1
  rwa [integral_const_unitCube] at h1

/-- A polynomial with vanishing moments is zero or non-constant. -/
theorem nonConstant_of_momentsVanish {n : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f ≠ 0)
    (h : MomentsVanish f) : NonConstant f := by
  rintro c rfl
  exact hf (by rw [eq_zero_of_momentsVanish_C h, map_zero])

theorem momentsVanish_iff_cubeIntC {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    MomentsVanish f ↔ ∀ m ≥ 1, Qbar.cubeIntC (f ^ m) = 0 := by
  unfold MomentsVanish
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  rw [← Qbar.integral_eval_eq_cubeIntC]
  simp only [map_pow]

/-- **`QbarReduction` holds** (paper, Proposition 3.1). -/
theorem qbarReduction : QbarReduction := by
  intro n f hf hmom
  obtain ⟨g, hga, hgc, hgm⟩ :=
    Qbar.exists_algebraic_of_moments_vanish f hf ((momentsVanish_iff_cubeIntC f).1 hmom)
  exact ⟨g, fun s => mem_algebraicClosure_iff.mpr (hga s), hgc,
    (momentsVanish_iff_cubeIntC g).2 hgm⟩

/-- **`R_KZ 0` holds**: in `0` variables every polynomial is constant. -/
theorem R_KZ_zero : R_KZ 0 := by
  intro f _ hnc _
  exact absurd (eq_C_of_isEmpty f) (hnc _)

/-- Problem 26 for `n` implies `R_KZ n` (vacuously). -/
theorem R_KZ_of_cube {n : ℕ} (h : Cube n) : R_KZ n := by
  intro f _ hnc hmom
  exact absurd (h f hmom) (by simpa using hnc 0)

/-- If there is no non-constant `ℚ̄` counterexample in `n` variables, Problem 26 holds for `n`. -/
theorem cube_of_noQbarCounterexample {n : ℕ}
    (h : ∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f → NonConstant f → ¬ MomentsVanish f) :
    Cube n := by
  intro f hmom
  by_contra hf
  obtain ⟨g, hga, hgc, hgm⟩ := qbarReduction n f hf hmom
  exact h g hga hgc hgm

/-- `Cube 0` (Problem 26 for `n = 0`). -/
theorem cube_zero : Cube 0 :=
  cube_of_noQbarCounterexample fun f _ hnc _ => hnc _ (eq_C_of_isEmpty f)

end Problem26

end
