module

public import Problem26.Thimble.S3
public import Problem26.Thimble.S2Push
public import Problem26.ThmZ.JacSA

/-!
# Étale data: the interface for the deformation in `Y` (paper, Sections 2 and 3)

`EtData n N`: a closed `SA ∅` subset `Y ⊆ ℂ^N`, "étale over `ℂ^n`" through the coordinates
`Z ↦ (Z (c j))_j`, presented by a retraction: `σ` is holomorphic on an open `O ⊇ Y`, maps `O` into
`Y`, is the identity on `Y`, does not change the coordinates `c j`, and depends only on them to
first order. (Geometrically `σ x` is the point of `Y` nearest to `x` in the same fibre over `ℂ^n`.)

`Piece`: étale data with a section `q : [0,1]^n → Y` and polynomials `U`, `B`; its value distribution
is `(U∘q)_* (B∘q dx)`.
-/

open MeasureTheory MvPolynomial Filter Topology Set
open OAI.NumberTheory.Transcendence Problem26 Problem26.Thimble

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- Étale data over `ℂ^n` in `ℂ^N`. -/
structure EtData (n N : ℕ) where
  /-- the base coordinates -/
  c : Fin n → Fin N
  c_inj : Function.Injective c
  Y : Set (Fin N → ℂ)
  O : Set (Fin N → ℂ)
  σ : (Fin N → ℂ) → (Fin N → ℂ)
  closed_Y : IsClosed Y
  sa_Y : Geo.SA ∅ (· ∈ Y)
  open_O : IsOpen O
  sa_O : Geo.SA ∅ (· ∈ O)
  sa_σ : Geo.SA ∅ σ
  Y_sub : Y ⊆ O
  σ_mem : ∀ x ∈ O, σ x ∈ Y
  σ_id : ∀ x ∈ Y, σ x = x
  σ_c : ∀ x ∈ O, ∀ j, σ x (c j) = x (c j)
  σ_diff : DifferentiableOn ℂ σ O
  /-- `σ` depends only on the base coordinates, to first order -/
  σ_fib : ∀ x ∈ O, ∀ v : Fin N → ℂ, (∀ j, v (c j) = 0) → fderiv ℂ σ x v = 0

namespace EtData

variable {n N : ℕ} (S : EtData n N)

/-- The lift of the `j`-th coordinate vector field of `ℂ^n`: `∂σ/∂x_{c j}`. -/
def E (j : Fin n) (Z : Fin N → ℂ) : Fin N → ℂ := fderiv ℂ S.σ Z (Pi.single (S.c j) 1)

/-- `∂U/∂z_j` along `Y`. -/
def dU (U : MvPolynomial (Fin N) ℂ) (j : Fin n) (Z : Fin N → ℂ) : ℂ :=
  ∑ k, eval Z (pderiv k U) * S.E j Z k

/-- `1 + |Z|²`. -/
def gr (Z : Fin N → ℂ) : ℝ := 1 + S3.Nn Z

/-- The size of the derivative of `U` along `Y`, weighted (paper, (3.3)), as a supremum:
`D(Z) = sup {|Σ_j m(z_j) w_j ∂_jU| : |w| ≤ 1, |Σ_j m(z_j) w_j E_j|² ≤ 1 + |Z|²}`. -/
def D (U : MvPolynomial (Fin N) ℂ) (Z : Fin N → ℂ) : ℝ :=
  sSup {t : ℝ | ∃ w : Fin n → ℂ, (∑ j, ‖w j‖ ^ 2 ≤ 1) ∧
    S3.Nn (fun k => ∑ j, (weight (Z (S.c j)) : ℂ) * w j * S.E j Z k) ≤ gr Z ∧
    t = ‖∑ j, (weight (Z (S.c j)) : ℂ) * w j * S.dU U j Z‖}

/-- The weighted asymptotic critical values of `U` on `Y` (paper, Proposition 4.3). -/
def KD (U : MvPolynomial (Fin N) ℂ) : Set ℂ :=
  {a | ∃ z : ℕ → (Fin N → ℂ), (∀ k, z k ∈ S.Y) ∧ Tendsto (fun k => S.D U (z k)) atTop (𝓝 0) ∧
    Tendsto (fun k => ev U (z k)) atTop (𝓝 a)}

end EtData

/-- A cube in a smooth affine variety, with its data (paper, Proposition 3.3). -/
structure Piece where
  n : ℕ
  N : ℕ
  S : EtData n N
  q : (Fin n → ℝ) → (Fin N → ℂ)
  sa_q : Geo.SA ∅ q
  cont_q : ContinuousOn q (cube n)
  q_mem : ∀ x ∈ cube n, q x ∈ S.Y
  q_c : ∀ x ∈ cube n, ∀ j, q x (S.c j) = (x j : ℂ)
  U : MvPolynomial (Fin N) ℂ
  B : MvPolynomial (Fin N) ℂ
  hU : QbarCoeffs U
  hB : QbarCoeffs B

namespace Piece

/-- `∫ X dν` for the value distribution `ν = (U∘q)_*(B∘q dx)` of the piece. -/
def int (p : Piece) (X : ℂ → ℂ) : ℂ := ∫ x in cube p.n, X (ev p.U (p.q x)) * ev p.B (p.q x)

end Piece

/-! ## Statements of the geometric blocks -/

/-- **S1 on `Y`** (paper, Proposition 4.3). -/
def EtKDFinite : Prop := ∀ (n N : ℕ) (S : EtData n N) (U : MvPolynomial (Fin N) ℂ), QbarCoeffs U →
  (S.KD U).Finite ∧ S.KD U ⊆ (KZ.Qbar : Set ℂ)

/-- The Möbius map `s ↦ s/(1 - c s)`. It is used to bend cones, so that they avoid given points. -/
def mob (c s : ℂ) : ℂ := s / (1 - c * s)

/-- **S2 on `Y`: the push** (paper, Proposition 4.5; here for a cone bent by `mob c`). -/
def EtPush : Prop := ∀ (p : Piece) (c : ℂ), c ∈ KZ.Qbar →
  (∀ x ∈ cube p.n, ‖c‖ * (‖ev p.U (p.q x)‖ + 1) ≤ 1 / 2) →
  ∀ (α₁ γ₁ γ₂ α₂ : ℝ), -Real.pi < α₁ → α₁ < γ₁ → γ₁ < γ₂ → γ₂ < α₂ →
  α₂ ≤ Real.pi → (∀ s, mob c s ∈ closedCone α₁ α₂ → s ∉ p.S.KD p.U) → ∀ δ : ℝ, 0 < δ →
  ∃ P : ℝ × (Fin p.n → ℝ) → (Fin p.N → ℂ), Geo.SA ∅ P ∧ ContinuousOn P (Icc 0 1 ×ˢ cube p.n) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube p.n, P (t, x) ∈ p.S.Y) ∧
    (∀ x ∈ cube p.n, P (0, x) = p.q x) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube p.n, ∀ j, (x j = 0 ∨ x j = 1) →
      P (t, x) (p.S.c j) = (x j : ℂ)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube p.n, ‖c‖ * ‖ev p.U (P (t, x))‖ ≤ 3 / 4) ∧
    (∀ x ∈ cube p.n, mob c (ev p.U (P (1, x))) ∈ openCone γ₁ γ₂ → ‖ev p.U (P (1, x))‖ < δ)

/-- **S3 in `ℂ^N`, preserving a closed `Y`** (paper, Proposition 4.6). -/
def EtContract : Prop := ∀ (N : ℕ) (Y : Set (Fin N → ℂ)), Geo.SA ∅ (· ∈ Y) →
  ∀ f : MvPolynomial (Fin N) ℂ, QbarCoeffs f → ∀ c : ℂ, c ∈ KZ.Qbar →
  ∀ γ₁ γ₂ : ℝ, -Real.pi < γ₁ → γ₁ < γ₂ → γ₂ ≤ Real.pi →
    Complex.exp (γ₁ * Complex.I) ∈ KZ.Qbar → Complex.exp (γ₂ * Complex.I) ∈ KZ.Qbar →
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℝ × (Fin N → ℂ) → (Fin N → ℂ),
      Geo.SA ∅ G ∧ Measurable G ∧ ContinuousOn G (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ) ∧
      (∀ z, G (0, z) = z) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ z ∈ Y, G (s, z) ∈ Y) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ z j, (z j = 0 ∨ z j = 1) → G (s, z) j = z j) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ z, mob c (ev f (G (s, z))) ∈ openCone γ₁ γ₂ →
        mob c (ev f z) ∈ openCone γ₁ γ₂) ∧
      (∀ ε : ℝ, 0 < ε → ∃ s₀ : ℝ, s₀ < 1 ∧
        ∀ s ∈ Set.Ico s₀ 1, ∀ z, ‖ev f z‖ < δ → ‖ev f (G (s, z))‖ < ε) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ z, ‖ev f (G (s, z))‖ ≤ max ‖ev f z‖ 1)

/-- The current density `det ∂(conj (U∘P), P_{c 1}, …, P_{c n}) / ∂(u_0, …, u_n)`. -/
def etJac {n N : ℕ} (c : Fin n → Fin N) (U : MvPolynomial (Fin N) ℂ)
    (P : (Fin (n + 1) → ℝ) → (Fin N → ℂ)) (u : Fin (n + 1) → ℝ) : ℂ :=
  Matrix.det (Matrix.of fun i k : Fin (n + 1) =>
    (Fin.cases (fderiv ℝ (fun w => (starRingEnd ℂ) (ev U (P w))) u)
      (fun j => fderiv ℝ (fun w => P w (c j)) u) i : (Fin (n + 1) → ℝ) →L[ℝ] ℂ) (Pi.single k 1))

/-- The face Jacobian of `x ↦ P(t, x)`. -/
def etFaceDet {n N : ℕ} (c : Fin n → Fin N) (P : (Fin (n + 1) → ℝ) → (Fin N → ℂ)) (t : ℝ)
    (x : Fin n → ℝ) : ℂ := faceDet (fun u j => P u (c j)) t x

/-- **S4 on `Y`: Stokes** for `X(U) B dz_1 ∧ … ∧ dz_n` (paper, proof of Theorem 4.2). -/
def EtStokes : Prop := ∀ (n N : ℕ) (S : EtData n N) (U B : MvPolynomial (Fin N) ℂ), QbarCoeffs U →
  QbarCoeffs B → ∀ (T : ℚ) (P : (Fin (n + 1) → ℝ) → (Fin N → ℂ)), 0 < T → Geo.SA ∅ P →
    ContinuousOn P (box n T) → (∀ u ∈ box n T, P u ∈ S.Y) →
    (∀ u ∈ box n T, ∀ j : Fin n, (u j.succ = 0 ∨ u j.succ = 1) → P u (S.c j) = (u j.succ : ℂ)) →
    IntegrableOn (etJac S.c U P) (box n T) ∧
    ∀ X : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) X → HasCompactSupport X →
      ∫ u in box n T, dbar X (ev U (P u)) * (ev B (P u) * etJac S.c U P u)
        = (∫ x in cube n, X (ev U (P (Fin.cons (T : ℝ) x))) * ev B (P (Fin.cons (T : ℝ) x))
              * etFaceDet S.c P T x)
          - ∫ x in cube n, X (ev U (P (Fin.cons 0 x))) * ev B (P (Fin.cons 0 x))
              * etFaceDet S.c P 0 x

/-- The region `{s : mob c (ω (s - a)) ∈ openCone γ₁ γ₂}`: a cone with apex `a`, rotated by `ω⁻¹`
and bent by `mob c`. For `c = 0`, `ω = 1` it is `a + openCone γ₁ γ₂`. -/
def reg (a ω c : ℂ) (γ₁ γ₂ : ℝ) : Set ℂ := {s | mob c (ω * (s - a)) ∈ openCone γ₁ γ₂}

/-- The closed version of `reg`, without the apex. -/
def cReg (a ω c : ℂ) (γ₁ γ₂ : ℝ) : Set ℂ := {s | mob c (ω * (s - a)) ∈ closedCone γ₁ γ₂}

/-- A thimble current of the functional `ν` on `reg a ω c γ₁ γ₂` (paper, Definition 3.1). -/
def HasThimble (ν : (ℂ → ℂ) → ℂ) (a ω c : ℂ) (γ₁ γ₂ : ℝ) : Prop :=
  ∃ (N : ℕ) (F g : (Fin N → ℝ) → ℂ), Geo.SA ∅ F ∧ Geo.SA ∅ g ∧
    (∀ K, IsCompact K → K ⊆ reg a ω c γ₁ γ₂ → IntegrableOn g (F ⁻¹' K)) ∧
    (∀ X : ℂ → ℂ, IsTestFn (reg a ω c γ₁ γ₂) X → ∫ u, dbar X (F u) * g u = ν X) ∧
    (∃ R : ℝ, ∀ u, g u ≠ 0 → ‖F u‖ ≤ R) ∧ ∀ u, g u ≠ 0 → ‖c * (ω * (F u - a))‖ ≤ 3 / 4

/-- Admissible angles: in `(-π, π)`, increasing, opening `< π`, algebraic directions. -/
def GoodAngles (γ₁ γ₂ : ℝ) : Prop := -Real.pi < γ₁ ∧ γ₁ < γ₂ ∧ γ₂ < Real.pi ∧ γ₂ - γ₁ < Real.pi ∧
  Complex.exp (γ₁ * Complex.I) ∈ KZ.Qbar ∧ Complex.exp (γ₂ * Complex.I) ∈ KZ.Qbar

/-- **Thimble theorem for one piece** (paper, Theorem 4.2). -/
def EtThimble : Prop := ∀ (p : Piece) (a ω c : ℂ), a ∈ KZ.Qbar → ω ∈ KZ.Qbar → ω ≠ 0 →
  c ∈ KZ.Qbar → (∀ x ∈ cube p.n, ‖c‖ * (‖ω * (ev p.U (p.q x) - a)‖ + 1) ≤ 1 / 2) →
  ∀ γ₁ γ₂ : ℝ, GoodAngles γ₁ γ₂ → (∀ s ∈ cReg a ω c γ₁ γ₂, s ∉ p.S.KD p.U) →
    HasThimble p.int a ω c γ₁ γ₂

/-- **Decomposition into pieces** (paper, Lemma 3.1 and Proposition 3.3). -/
def PieceDecomp : Prop := ∀ (N : ℕ) (f g : (Fin N → ℝ) → ℂ), Geo.SA ∅ f → Geo.SA ∅ g →
  (∀ m : ℕ, Integrable (fun x => f x ^ m * g x)) →
  ∃ (r : ℕ) (p : Fin r → Piece), ∀ X : ℂ → ℂ, Measurable X →
    (∀ R : ℝ, ∃ C : ℝ, ∀ s, ‖s‖ ≤ R → ‖X s‖ ≤ C) →
    Integrable (fun x => X (f x) * g x) ∧ ∫ x, X (f x) * g x = ∑ i, (p i).int X

end SemialgMoments

end
