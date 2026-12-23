module

public import Problem26.Thimble.EBridge
public import Problem26.Thimble.S2Push
public import Problem26.Thimble.S3

/-! `ThimbleCurrent n` from S4 (Stokes): S1, S2, S3, E1 and E2 are supplied here, and S4 itself is
`Problem26.S4.s4Stokes`. With it, this is Theorem 12.1 of the paper. -/

@[expose] public section

namespace Problem26.Thimble

theorem thimbleCurrent_of_S4 {n : ℕ} (h4 : S4Stokes n) : ThimbleCurrent n :=
  thimbleCurrent_of_S2_S3_S4' (s2Push n) (S3.s3Contract n) h4

end Problem26.Thimble
