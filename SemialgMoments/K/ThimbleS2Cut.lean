module

public import Problem26.Thimble.S2Cut
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThimbleClaims
public import SemialgMoments.K.S1Poly

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.Thimble.S2Cut`. -/

open MvPolynomial Filter Topology Set Metric
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.Thimble.S2 Problem26 Problem26.Thimble
namespace SemialgMoments.K.S2

/-! ## Basic properties -/

/-! ## Rational covers -/

/-! ## Semialgebraicity -/

theorem sa_chi (t : Finset (ℚ × ℚ × ℚ)) (δ₀ R : ℚ) :
    Geo.SA kk (chi t (δ₀ : ℝ) (R : ℝ)) := by
  unfold chi radc angc bump unitc cpt rad
  sadef

end SemialgMoments.K.S2

end
