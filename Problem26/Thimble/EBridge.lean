module

public import Problem26.Thimble.S1Bridge
public import Problem26.Thimble.E1
public import Problem26.Thimble.E2

/-!
# `ThimbleCurrent n` and `SectorRep n` from S2, S3, S4

E1 (`TameMass`, `Thimble/E1.lean`) and E2 (`SACalculus n`, `Thimble/E2.lean`) are supplied here, and
S1 in `Thimble/S1Bridge.lean`. The `SectorRep` version is not used in the main proof.
-/

@[expose] public section

namespace Problem26.Thimble

variable {n : ℕ}

/-- `ThimbleCurrent n` from S2, S3, S4 (S1, E1, E2 discharged). -/
theorem thimbleCurrent_of_S2_S3_S4' (h2 : S2Push n) (h3 : S3Contract n) (h4 : S4Stokes n) :
    ThimbleCurrent n :=
  thimbleCurrent_of_S2_S3_S4 h2 h3 h4 tameMass sACalculus

/-- `SectorRep n` from S2, S3, S4 (S1, E1, E2 discharged). -/
theorem sectorRep_of_S2_S3_S4' (h2 : S2Push n) (h3 : S3Contract n) (h4 : S4Stokes n) :
    SectorRep n :=
  sectorRep_of_S2_S3_S4 h2 h3 h4 tameMass sACalculus

end Problem26.Thimble

end
