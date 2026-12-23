module

public import Problem26.Claims
public import Problem26.Dbar
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic

/-!
# Level 2½: the statements `SectorRep n`, `ZGen`, `ThimbleCurrent n`

They lie between `ThimbleMellin n` (`Problem26.Claims`) and the geometric construction:

```
ThimbleMellin n  ⇐  LemmaA n ∧ SectorRep n ∧ ZGen        (Problem26.LayerA; paper, Section 6)
SectorRep n      ⇐  ThimbleCurrent n                      (Problem26.LayerC1; paper, Section 5)
```

All three are proved: `ZGen` is `Problem26.ThmZ.zGen_mathlib`, and `ThimbleCurrent n` is
`Problem26.Thimble.thimbleCurrent_of_S4` applied to `Problem26.S4.s4Stokes n`.

Imports: Mathlib, and from OAI only the small semialgebraic calculus `Geo.SA.Arithmetic`
(`Geo.SA k f`: every coordinate of `f` is first-order definable over `ℝ` with parameters in `k`;
`k = ∅` = definable over the real algebraic numbers). Measurability of `SA ∅` functions needs OAI's
quantifier elimination (a much larger import), so where it is used it is stated explicitly as an
extra (true, redundant) hypothesis `Measurable`.
-/

open MeasureTheory MvPolynomial Filter Topology
open OAI.NumberTheory.Transcendence

@[expose] public section

namespace Problem26

/-- The usual hypotheses on the sector `S_0 = sector ρ θ₁ θ₂` (as in `ThimbleMellin`): `ρ > 0`,
`-π < θ₁ < θ₂ ≤ π`, opening `< π`, and algebraic boundary directions `e^{iθ_k} ∈ ℚ̄`. -/
def GoodSector (ρ θ₁ θ₂ : ℝ) : Prop :=
  0 < ρ ∧ -Real.pi < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ ≤ Real.pi ∧ θ₂ - θ₁ < Real.pi ∧
    Complex.exp (θ₁ * Complex.I) ∈ KZ.Qbar ∧ Complex.exp (θ₂ * Complex.I) ∈ KZ.Qbar

/-- **`SectorRep n`** (paper, Proposition 5.3, on the sector, together with the integrability
(6.4)). For a non-constant `ℚ̄` counterexample `f` there are a good sector `S_0 = sector ρ θ₁ θ₂`, a
sign `ε = ±1`, and `SA ∅` functions `F, g : ℝ^N → ℂ` with `g ≠ 0 ⇒ F ∈ S_0`, such that
`(Φ_real(s) − 1/s) dA = ε π F_*(g du)` as measures on `S_0` (tested against `C_c(S_0)`), and
`‖F‖^{w₀-1}‖g‖` is integrable for some `w₀ > 0`.

The conjuncts `Measurable F ∧ Measurable g` follow from `SA ∅` by OAI's quantifier elimination
(`KZ/SAMeasure.lean`); stating them avoids importing that part of OAI here.

Proved from `ThimbleCurrent n`, with `ε = −1`: `Problem26.LayerC1.sectorRep_of_thimbleCurrent`. -/
def SectorRep (n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f → NonConstant f → MomentsVanish f →
    ∃ ρ θ₁ θ₂ : ℝ, GoodSector ρ θ₁ θ₂ ∧
    ∃ (N : ℕ) (F g : (Fin N → ℝ) → ℂ) (ε : ℂ) (w₀ : ℝ), (ε = 1 ∨ ε = -1) ∧ 0 < w₀ ∧
      Geo.SA ∅ F ∧ Geo.SA ∅ g ∧ Measurable F ∧ Measurable g ∧
      (∀ u, g u ≠ 0 → F u ∈ sector ρ θ₁ θ₂) ∧
      Integrable (fun u => ‖F u‖ ^ (w₀ - 1) * ‖g u‖) ∧
      ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ sector ρ θ₁ θ₂ →
        ∫ s in sector ρ θ₁ θ₂, φ s * (PhiReal f s - s⁻¹) = ε * Real.pi * ∫ u, φ (F u) * g u

/-- **`ZGen`** ("Theorem Z"; the last assertion of Theorem 6.5 of the paper). Let `t ≥ 0` (bounded)
and `g` be `SA ∅` on `ℝ^N`, with `t^{w₀}|g|` integrable for some `w₀ > 0`. If `A` is real-analytic
on `(0,∞)`, equal to `∫ t^w g` for `w ≥ w₀`, and `w · A(w) → L` as `w → 0⁺`, then `L ∈ periodRing`.
(`t u ^ w` is `Real.rpow`; `0 ^ w = 0` for `w > 0`.)

Integrability is assumed only at the one exponent `w₀`, which may be large. Integrability for all
`w ∈ (0,1]` would be too strong a hypothesis for Layer A. The first assertion of Theorem 6.5 (the
holomorphy of `Q(w) I(w)` in a half-plane) is not formalised.

Proved: `Problem26.ThmZ.zGen_mathlib`. -/
def ZGen : Prop :=
  ∀ (N : ℕ) (t : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → ℂ) (C w₀ : ℝ) (A : ℝ → ℂ) (L : ℂ),
    Geo.SA ∅ t → Geo.SA ∅ g → (∀ u, 0 ≤ t u ∧ t u ≤ C) → 0 < w₀ →
    Integrable (fun u => t u ^ w₀ * ‖g u‖) →
    AnalyticOnNhd ℝ A (Set.Ioi 0) →
    (∀ w, w₀ ≤ w → A w = ∫ u, ((t u ^ w : ℝ) : ℂ) * g u) →
    Tendsto (fun w : ℝ => (w : ℂ) * A w) (𝓝[>] 0) (𝓝 L) → L ∈ KZ.periodRing

/-- **`ThimbleCurrent n`** (paper, Definition 5.1 and Theorem 12.1: every non-constant `f` has a
thimble current). For every non-constant `f ∈ ℚ̄[x_1..x_n]` (no moment hypothesis) there are
* a good sector `S_0 = sector ρ θ₁ θ₂`,
* an open preconnected `V ⊆ ℂ ∖ {0}` containing `S_0`, and `R ≥ sup_Q |f|` with a point `s ∈ V`,
  `|s| > R`,
* `F, g : ℝ^N → ℂ` measurable (the current is `λ = F_*(g du)`) with
  (a) `g` integrable on `F⁻¹(K)` for every compact `K ⊆ V`,
  (b) `∫ (∂X/∂s̄)(F u) g(u) du = ∫_Q X(f(x)) dx` for every `X ∈ C_c^∞(V)`,
  (c) `g = 0` a.e. on `F⁻¹{|s| > R}`,
* and `SA ∅` functions `F₀, g₀` equal to `F, g` on `F⁻¹(S_0)`, with `g₀ = 0` off `F⁻¹(S_0)`
  (i.e. "`F, g` restricted to `F⁻¹(S_0)` are `SA ∅`"), and `‖F₀‖^{w₀-1}‖g₀‖` integrable, `w₀ > 0`.

This is exactly the input of `Problem26.LayerC1.sectorRep_of_thimbleCurrent`. It is more general
than Definition 5.1 of the paper: `V` need not be a cone, `ρ` is arbitrary, `F` and `g` need only be
measurable, and the integrability for some `w₀` is part of the data, whereas the paper deduces it
from (a) by Lemma 6.3. None of this generality is used: the construction in
`Problem26.Thimble.Assembly` takes `ρ = 1`, for `V` the open infinite sector `{γ₁ < arg s < γ₂}`
(connected, `0 ∉ V`, reaches the far field), and semialgebraic `F`, `g`. Measurability is stated
explicitly, as in `SectorRep`.

Proved: `Problem26.Thimble.thimbleCurrent_of_S4` applied to `Problem26.S4.s4Stokes n`. -/
def ThimbleCurrent (n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f → NonConstant f →
    ∃ ρ θ₁ θ₂ : ℝ, GoodSector ρ θ₁ θ₂ ∧
    ∃ (V : Set ℂ) (R : ℝ), IsOpen V ∧ IsPreconnected V ∧ (0 : ℂ) ∉ V ∧ sector ρ θ₁ θ₂ ⊆ V ∧
      (∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, ‖MvPolynomial.eval (fun i => (x i : ℂ)) f‖ ≤ R) ∧
      (∃ s ∈ V, R < ‖s‖) ∧
    ∃ (N : ℕ) (F g : (Fin N → ℝ) → ℂ), Measurable F ∧ Measurable g ∧
      (∀ K, IsCompact K → K ⊆ V → IntegrableOn g (F ⁻¹' K)) ∧
      (∀ X : ℂ → ℂ, IsTestFn V X →
        ∫ u, dbar X (F u) * g u
          = ∫ x in Set.Icc (0 : Fin n → ℝ) 1, X (MvPolynomial.eval (fun i => (x i : ℂ)) f)) ∧
      (∀ᵐ u, R < ‖F u‖ → g u = 0) ∧
    ∃ (F₀ g₀ : (Fin N → ℝ) → ℂ) (w₀ : ℝ), 0 < w₀ ∧
      Geo.SA ∅ F₀ ∧ Geo.SA ∅ g₀ ∧ Measurable F₀ ∧ Measurable g₀ ∧
      (∀ u, F u ∈ sector ρ θ₁ θ₂ → F₀ u = F u ∧ g₀ u = g u) ∧
      (∀ u, F u ∉ sector ρ θ₁ θ₂ → g₀ u = 0) ∧
      Integrable (fun u => ‖F₀ u‖ ^ (w₀ - 1) * ‖g₀ u‖)

end Problem26

end
