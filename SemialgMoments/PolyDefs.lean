module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Polynomial moments: trusted definitions (Mathlib only)
-/

open MeasureTheory

@[expose] public section

namespace SemialgMoments

/-- The value of a complex polynomial at a real point. -/
noncomputable def evR {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) f

/-- `M_m = Σ_i ∫_{[0,1]^{n_i}} f_i^m h_i dx` (paper, Theorem 1.9). -/
noncomputable def polyMoment {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (m : ℕ) : ℂ :=
  ∑ i, ∫ x in Set.Icc (0 : Fin (n i) → ℝ) 1, evR (f i) x ^ m * evR (h i) x

end SemialgMoments

end
