module

public import Problem26.Statement
public import Problem26.KZPeriods

/-!
# Problem 26: the intermediate statements (Mathlib only)

Each statement below is a `Prop`-valued `def`, so that it can be read against Mathlib's definitions
alone. All of them are proved, in the files named here. The final theorem is `Problem26.problem26`
(`Problem26.Final`).

## Level 1 (the two statements from which `Problem26` is deduced)

* `QbarReduction`: reduction to algebraic coefficients (paper, Proposition 3.1). Proved:
  `Problem26.qbarReduction` (`Problem26.Cheap`).
* `R_KZ n`: a non-constant `ℚ̄` counterexample in `n` variables would make `(2πi)⁻¹` a period
  (paper, Theorem 1.1, for algebraic coefficients). Proved for `n = 0` by `Problem26.R_KZ_zero`
  (`Problem26.Cheap`; there is no non-constant `f` in 0 variables) and for `n ≥ 1` inside
  `Problem26.problem26_of_sectorRep` (`Problem26.LayerTop`), by `Problem26.Route.R_KZ_of_route`.

`Problem26.problem26_of_claims` (`Problem26.Main`) deduces `Problem26` from these two statements
and `(2πi)⁻¹ ∉ KZ.periodRing`, which comes from OAI (paper, Theorem 1.2).

Since `(2πi)⁻¹ ∉ KZ.periodRing`, `R_KZ n` is *equivalent* to "there is no non-constant `ℚ̄`
counterexample in `n` variables", and (with `QbarReduction`) to `Cube n`
(`Problem26.R_KZ_iff_cube`). So `R_KZ n` is exactly Problem 26 for that `n`, in the form in which
the proof attacks it.

## Level 2 (decomposition of `R_KZ n`)

* `LemmaA n`: the bulk estimate (paper, Lemma 4.6). Proved: `Problem26.LemmaAProof.lemmaA`.
* `ThimbleMellin n`: the Mellin transform of the sector identity, with the period property of the
  limit (paper, Section 6). Proved: see the end of this file.

`RouteClaims n = LemmaA n ∧ ThimbleMellin n`, and `Problem26.Route.R_KZ_of_route :
RouteClaims n → R_KZ n` is the last step of the proof of Proposition 6.6 of the paper: let `w → 0⁺`.
-/

open MeasureTheory MvPolynomial Filter Topology

@[expose] public section

namespace Problem26

/-! ## Level 1 -/

/-- All moments `∫_{[0,1]^n} f^m` (`m ≥ 1`) vanish. -/
def MomentsVanish {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∫ x in Set.Icc (0 : Fin n → ℝ) 1, (MvPolynomial.eval (fun i => (x i : ℂ)) f) ^ m = 0

/-- All coefficients are algebraic numbers (lie in `ℚ̄ = algebraicClosure ℚ ℂ`). -/
def QbarCoeffs {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ s, f.coeff s ∈ KZ.Qbar

/-- `f` is not a constant polynomial. -/
def NonConstant {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ c : ℂ, f ≠ C c

/-- **`QbarReduction`** (paper, Proposition 3.1): reduction to algebraic coefficients. A nonzero
complex counterexample in `n` variables yields a non-constant counterexample in the same number of
variables with coefficients in `ℚ̄`. (Non-constancy is automatic: for `f = C c` the first moment is
`c`.)

Proved: `Problem26.qbarReduction` (`Problem26.Cheap`). -/
def QbarReduction : Prop :=
  ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℂ), f ≠ 0 → MomentsVanish f →
    ∃ g : MvPolynomial (Fin n) ℂ, QbarCoeffs g ∧ NonConstant g ∧ MomentsVanish g

/-- **`R_KZ n`** (paper, Theorem 1.1, for algebraic coefficients and with `1/(2πi)` in place of
`1/π`). If `f` has coefficients in `ℚ̄`, is non-constant and all its moments vanish, then `1/(2πi)`
is a Kontsevich–Zagier period.

Equivalently (as `2i ∈ ℚ̄`): `1 ∈ 2πi · periodRing`, or `π⁻¹ ∈ periodRing`.
Since `(2πi)⁻¹ ∉ periodRing` (OAI), `R_KZ n` says exactly that no such `f` exists.

Proved for every `n` (see the module docstring). -/
def R_KZ (n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f → NonConstant f → MomentsVanish f →
    ((2 * Real.pi * Complex.I : ℂ))⁻¹ ∈ KZ.periodRing

/-! ## Level 2 -/

/-- `Φ_real(s) = ∫_{[0,1]^n} dx / (s − f(x))` (`Φ` in the paper, (4.1)), a Lebesgue (Bochner)
integral. It converges absolutely for almost every `s ∈ ℂ`; elsewhere Mathlib's junk value `0` is
used, which does not matter below (it is integrated against `dA(s)`). -/
noncomputable def PhiReal {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (s : ℂ) : ℂ :=
  ∫ x in Set.Icc (0 : Fin n → ℝ) 1, (s - MvPolynomial.eval (fun i => (x i : ℂ)) f)⁻¹

/-- The open sector `S_0 = {s : 0 < |s| < ρ, θ₁ < arg s < θ₂}`. (`Complex.arg` takes values in
`(-π, π]`.) -/
def sector (ρ θ₁ θ₂ : ℝ) : Set ℂ :=
  {s | 0 < ‖s‖ ∧ ‖s‖ < ρ ∧ θ₁ < Complex.arg s ∧ Complex.arg s < θ₂}

/-- The integrand of `B(w)`: `|s|^w · (s / s̄²) · Φ_real(s)`. The weight `|s|^w · s / s̄²` has
modulus `|s|^{w-1}`; the paper uses the simpler weight `|s|^{w-1}` instead (Section 6 and Appendix
C), and the estimates are the same. -/
noncomputable def mellinIntegrand {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : ℝ) (s : ℂ) : ℂ :=
  ((‖s‖ ^ w : ℝ) : ℂ) * (s / (starRingEnd ℂ s) ^ 2) * PhiReal f s

/-- `B(w) = ∫∫_{S_0} |s|^w (s/s̄²) Φ_real(s) dA(s)`; `dA` is Lebesgue measure on `ℂ`.
(Paper, Lemma 6.2, with a different weight.) -/
noncomputable def mellinB {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (ρ θ₁ θ₂ w : ℝ) : ℂ :=
  ∫ s in sector ρ θ₁ θ₂, mellinIntegrand f w s

/-- `a = ∫_{θ₁}^{θ₂} e^{2iθ} dθ = (ζ₂² − ζ₁²)/(2i)`, `ζ_k = e^{iθ_k}`. It takes the place of
the constant `c_S` of Lemma 6.1 of the paper, which belongs to the weight `|s|^{w-1}`. -/
noncomputable def sectorConst (θ₁ θ₂ : ℝ) : ℂ :=
  (Complex.exp (2 * θ₂ * Complex.I) - Complex.exp (2 * θ₁ * Complex.I)) / (2 * Complex.I)

/-- **`LemmaA n`** (the bulk estimate; paper, Lemma 4.6). For every nonzero `f` and every sector,
the integral `B(w)` converges absolutely and is bounded uniformly for `w ∈ (0,1]`.

Idea of proof: `|B(w)| ≤ ∫_Q ∫∫_{|s|<ρ} dA/(|s|^{1−w}|s−f(x)|) dx ≤ C ∫_Q (1 + log⁺ 1/|f|) dx`,
finite because `log|f| ∈ L¹(Q)` for every nonzero polynomial.

Proved: `Problem26.LemmaAProof.lemmaA` (file `Problem26/LemmaA.lean`). -/
def LemmaA (n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → ∀ ρ θ₁ θ₂ : ℝ, 0 < ρ →
    ∃ C : ℝ, ∀ w ∈ Set.Ioc (0 : ℝ) 1,
      IntegrableOn (mellinIntegrand f w) (sector ρ θ₁ θ₂) ∧ ‖mellinB f ρ θ₁ θ₂ w‖ ≤ C

/-- **`ThimbleMellin n`** (paper, Section 6: Lemma 6.4 together with the use of Theorem 6.5).
For a non-constant `ℚ̄` counterexample `f` there are a sector `S_0` near `0` with algebraic boundary
directions `ζ_k = e^{iθ_k} ∈ ℚ̄`, `0 < θ₂ − θ₁ < π`, a sign `ε = ±1` and a function `Z` on `(0,1]`
(the analytic continuation to small `w` of the integral over the thimble, which converges for large
`w`) such that
* (E1) `B(w) − a ρ^w / w = ε π Z(w)` for `w ∈ (0,1]`, and
* (E2) if `w · Z(w)` has a limit `L` as `w → 0⁺`, then `L ∈ periodRing`.

(E1) is the sector identity (`SectorRep` in `Problem26.SectorClaims`) integrated against
`|s|^w s/s̄²` over `S_0`, using `∫∫_{S_0} |s|^w (s/s̄²)(1/s) dA = a ρ^w / w`. (E2) follows from
Theorem Z (`ZGen`). The labels (E1), (E2) are local to this statement and to `Problem26.Route`; they
are unrelated to the blocks E1, E2 of `Problem26.Thimble.Claims`.

Proved: see the end of this file. -/
def ThimbleMellin (n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f → NonConstant f → MomentsVanish f →
    ∃ ρ θ₁ θ₂ : ℝ, 0 < ρ ∧ -Real.pi < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ ≤ Real.pi ∧ θ₂ - θ₁ < Real.pi ∧
      Complex.exp (θ₁ * Complex.I) ∈ KZ.Qbar ∧ Complex.exp (θ₂ * Complex.I) ∈ KZ.Qbar ∧
      ∃ (ε : ℂ) (Z : ℝ → ℂ), (ε = 1 ∨ ε = -1) ∧
        (∀ w ∈ Set.Ioc (0 : ℝ) 1,
          mellinB f ρ θ₁ θ₂ w - sectorConst θ₁ θ₂ * ((ρ ^ w : ℝ) : ℂ) / (w : ℂ)
            = ε * (Real.pi : ℂ) * Z w) ∧
        (∀ L : ℂ, Tendsto (fun w : ℝ => (w : ℂ) * Z w) (𝓝[>] 0) (𝓝 L) → L ∈ KZ.periodRing)

/-- The two level-2 statements for `n`. `Problem26.Route.R_KZ_of_route` proves
`RouteClaims n → R_KZ n`. -/
def RouteClaims (n : ℕ) : Prop := LemmaA n ∧ ThimbleMellin n

/-! ## Level 3: where `ThimbleMellin n` is proved

* `Problem26.LayerA.thimbleMellin_of_sectorRep` deduces `ThimbleMellin n` from `LemmaA n`,
  `SectorRep n` and `ZGen` (the last two are defined in `Problem26.SectorClaims`).
* `ZGen` (Theorem Z; the last assertion of Theorem 6.5 of the paper) is
  `Problem26.ThmZ.zGen_mathlib`.
* `SectorRep n` (paper, Proposition 5.3) follows from `ThimbleCurrent n` by
  `Problem26.LayerC1.sectorRep_of_thimbleCurrent`.
* `ThimbleCurrent n` (paper, Theorem 12.1) follows from Stokes' theorem for semialgebraic maps,
  `Problem26.S4.s4Stokes` (paper, Proposition 11.5), by `Problem26.Thimble.thimbleCurrent_of_S4`.

No notion of semialgebraic chain is needed: the thimble is given by a single continuous
semialgebraic map of `[0,2) × [0,1]^n`, and Stokes' theorem is stated in terms of its Jacobian
determinants.
-/

end Problem26

end
