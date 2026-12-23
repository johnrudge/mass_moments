module

public import SemialgMoments.Region
public import SemialgMoments.EtS1
public import SemialgMoments.EtS2
public import SemialgMoments.EtS3
public import SemialgMoments.EtS4
public import SemialgMoments.Pieces
public import SemialgMoments.Assembly

/-!
# The thimble theorem (paper, Theorem 4.2), with all blocks discharged
-/

@[expose] public section

namespace SemialgMoments

theorem etThimble : EtThimble := etThimble_of_blocks etKDFinite etPush etContract etStokes

/-- **The thimble theorem** for normalised semialgebraic pairs. -/
theorem thimbleThm : ThimbleThm := thimbleThm_of etThimble etKDFinite pieceDecomp

end SemialgMoments

end
#print axioms SemialgMoments.thimbleThm
