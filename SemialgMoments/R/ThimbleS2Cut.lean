module

public import Problem26.Thimble.S2Cut
public import SemialgMoments.R.Base
public import SemialgMoments.R.ThimbleClaims
public import SemialgMoments.R.S1Poly

/-! Real-parameter version (`SA univ` in place of `SA ∅`, real in place of rational or algebraic
coefficients) of the relevant part of `Problem26.Thimble.S2Cut`. -/

open MvPolynomial Filter Topology Set Metric
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence
open_orig Problem26.Thimble.S2 Problem26 Problem26.Thimble
namespace SemialgMoments.R.S2

/-! ## Basic properties -/

/-! ## Rational covers -/

/-! ## Semialgebraicity -/

theorem sa_chi (t : Finset (ℚ × ℚ × ℚ)) (δ₀ R : ℚ) :
    Geo.SA Set.univ (chi t (δ₀ : ℝ) (R : ℝ)) := by
  unfold chi radc angc bump unitc cpt rad
  sadef

end SemialgMoments.R.S2

end
