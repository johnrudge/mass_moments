module

public import SemialgMoments.PairThms
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.RingTheory.Complex
public import SemialgMoments.R.Pair
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Units
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeProof
public import OAI.NumberTheory.Transcendence.Proofs.PeriodComparison
public import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
public import OAI.NumberTheory.Transcendence.Proofs.ComparisonAndExponentials
public import Problem26.ThmZ.Main
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Subgraph
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Noetherian.Basic
public import SemialgMoments.Jump
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import SemialgMoments.Weyl
public import SemialgMoments.Principal
public import Mathlib.Probability.Moments.MGFAnalytic
public import SemialgMoments.New.BinomBeta
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import SemialgMoments.New.Conseq1
public import SemialgMoments.AlgThm
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import SemialgMoments.AlgPoly
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Polynomial.Taylor
public import SemialgMoments.Cauchy

/-!
# Rational powers are semialgebraic

`rpowQ β x = x^β` for `x > 0` and `0` otherwise, `β ∈ ℚ`, is semialgebraic over the real
algebraic numbers.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open OAI.NumberTheory.Transcendence

/-- `x ↦ x^β` on `x > 0`, extended by zero. -/
def rpowQ (β : ℚ) (x : ℝ) : ℝ := if 0 < x then x ^ (β : ℝ) else 0

theorem rpowQ_of_pos (β : ℚ) {x : ℝ} (hx : 0 < x) : rpowQ β x = x ^ (β : ℝ) := by simp [rpowQ, hx]

theorem rpowQ_of_nonpos (β : ℚ) {x : ℝ} (hx : x ≤ 0) : rpowQ β x = 0 := by simp [rpowQ, not_lt.2 hx]

theorem rpowQ_nonneg (β : ℚ) (x : ℝ) : 0 ≤ rpowQ β x := by
  unfold rpowQ
  split_ifs with h
  · exact (Real.rpow_pos_of_pos h _).le
  · exact le_rfl

theorem rpowQ_pow_den (β : ℚ) {x : ℝ} (hx : 0 < x) : rpowQ β x ^ β.den = x ^ β.num := by
  rw [rpowQ_of_pos β hx, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_intCast]
  congr 1
  have h : ((β : ℚ) : ℝ) = (β.num : ℝ) / (β.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den β).symm
  rw [h]
  field_simp

theorem sa_rpowQ (β : ℚ) : Geo.SA ∅ (rpowQ β) := by
  refine Geo.SA.of_unique
    (p := fun x y : ℝ => (0 < x ∧ 0 < y ∧ y ^ β.den = x ^ β.num) ∨ (x ≤ 0 ∧ y = 0)) (by sadef) ?_ ?_
  · intro x
    rcases lt_or_ge 0 x with h | h
    · exact .inl ⟨h, by rw [rpowQ_of_pos β h]; exact Real.rpow_pos_of_pos h _, rpowQ_pow_den β h⟩
    · exact .inr ⟨h, rpowQ_of_nonpos β h⟩
  · rintro x y (⟨hx, hy, e⟩ | ⟨hx, rfl⟩)
    · have h1 : rpowQ β x ^ β.den = y ^ β.den := by rw [rpowQ_pow_den β hx, e]
      have hpos : 0 < rpowQ β x := by rw [rpowQ_of_pos β hx]; exact Real.rpow_pos_of_pos hx _
      exact (pow_left_inj₀ hpos.le hy.le β.den_ne_zero).mp h1
    · exact rpowQ_of_nonpos β hx

end SemialgMoments.ArithVar
