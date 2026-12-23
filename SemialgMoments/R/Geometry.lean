module

public import SemialgMoments.Geometry
public import SemialgMoments.R.Base
public import SemialgMoments.R.Region
public import SemialgMoments.R.EtS1
public import SemialgMoments.R.EtS2
public import SemialgMoments.R.EtS3
public import SemialgMoments.R.EtS4
public import SemialgMoments.R.Pieces
public import SemialgMoments.R.Assembly

/-! Real-parameter version (`SA univ` in place of `SA ∅`, real in place of rational or algebraic
coefficients) of the relevant part of `SemialgMoments.Geometry`. -/

@[expose] public section

namespace SemialgMoments.R

theorem etThimble : EtThimble := etThimble_of_blocks etKDFinite etPush etContract etStokes

/-- **The thimble theorem** for normalised semialgebraic pairs. -/
theorem thimbleThm : ThimbleThm := thimbleThm_of etThimble etKDFinite pieceDecomp

end SemialgMoments.R

end
