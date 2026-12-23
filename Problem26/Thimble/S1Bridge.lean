module

public import Problem26.Thimble.Assembly
public import Problem26.S1.Poly

/-!
# S1 from `Problem26.S1` (paper, Theorem 8.2)

`KD f` (Thimble/Claims.lean) is definitionally `Problem26.S1.KDpoly f` (same weight
`min(|w|, |1-w|)`, same `D = √(Σ_j (m(z_j) |∂_j f(z)|)²)`), so `S1Finite n` is
`Problem26.S1.kd_finite_poly`. Hence `ThimbleCurrent n` (and `SectorRep n`) follow from
S2, S3, S4, E1 and E2. The `SectorRep` version is not used in the main proof.
-/

@[expose] public section

namespace Problem26.Thimble

variable {n : ℕ}

theorem KD_eq_KDpoly (f : MvPolynomial (Fin n) ℂ) : KD f = Problem26.S1.KDpoly f := rfl

/-- **S1** holds for every `n` (`Problem26.S1.kd_finite_poly`). -/
theorem s1Finite (n : ℕ) : S1Finite n := fun f hq => by
  rw [KD_eq_KDpoly]
  exact Problem26.S1.kd_finite_poly f fun d => mem_algebraicClosure_iff.1 (hq d)

/-- `ThimbleCurrent n` from S2, S3, S4, E1, E2 (S1 discharged). -/
theorem thimbleCurrent_of_S2_S3_S4 (h2 : S2Push n) (h3 : S3Contract n) (h4 : S4Stokes n)
    (hE1 : TameMass) (hE2 : SACalculus n) : ThimbleCurrent n :=
  thimbleCurrent_of_blocks (s1Finite n) h2 h3 h4 hE1 hE2

/-- `SectorRep n` from S2, S3, S4, E1, E2 (S1 discharged; Layer C1). -/
theorem sectorRep_of_S2_S3_S4 (h2 : S2Push n) (h3 : S3Contract n) (h4 : S4Stokes n)
    (hE1 : TameMass) (hE2 : SACalculus n) : SectorRep n :=
  sectorRep_of_blocks (s1Finite n) h2 h3 h4 hE1 hE2

end Problem26.Thimble

end
