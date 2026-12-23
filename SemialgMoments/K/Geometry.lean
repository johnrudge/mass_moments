module

public import SemialgMoments.Geometry
public import SemialgMoments.K.Base
public import SemialgMoments.K.Region
public import SemialgMoments.K.EtS1
public import SemialgMoments.K.EtS2
public import SemialgMoments.K.EtS3
public import SemialgMoments.K.EtS4
public import SemialgMoments.K.Pieces
public import SemialgMoments.K.Assembly

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `SemialgMoments.Geometry`. -/

@[expose] public section

variable [SemialgMoments.K.Coeff]

namespace SemialgMoments.K

theorem etThimble : EtThimble := etThimble_of_blocks etKDFinite etPush etContract etStokes

/-- **The thimble theorem** for normalised semialgebraic pairs. -/
theorem thimbleThm : ThimbleThm := thimbleThm_of etThimble etKDFinite pieceDecomp

end SemialgMoments.K

end
