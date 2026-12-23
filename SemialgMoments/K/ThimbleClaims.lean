module

public import Problem26.Thimble.Claims
public import SemialgMoments.K.Base

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.Thimble.Claims`. -/

open MeasureTheory MvPolynomial Filter Topology Set
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.Thimble Problem26
namespace SemialgMoments.K

variable {n : ℕ}

/-! ## Basic objects -/

/-! ## S1: the finiteness lemma -/

/-! ## S2: the push -/

/-! ## S3: the contraction to the zero fibre -/

/-! ## S4: Stokes on the box -/

/-! ## The auxiliary blocks E1 and E2 -/

/-- **E1 (`TameMass`)** (cube paper, Lemma 6.3). An `SA kk` density `g₀` pushed forward by an `SA kk` map
`F₀`, with `|F₀| ≤ ρ` on `{g₀ ≠ 0}` and finite mass over every `{|F₀| ≥ r}`, `r > 0`, has
`|F₀|^{w₀-1} |g₀|` integrable for some `w₀ > 0`. Idea of proof: in a `Rect` chart `|F₀∘τ| ~ u^a`,
`|g₀∘τ · Jτ| ~ u^b`; finite mass over `{|F₀| ≥ r}` forces `b_j > -1` whenever `a_j = 0`, so every
chart integral converges for large `w₀`. (Equivalently: `r ↦ ∫_{|F₀| ≥ r} |g₀|` is a constructible
function, hence `O(r^{-A})`.)

Proved: `Problem26.Thimble.tameMass`. -/
def TameMass : Prop :=
  ∀ (N : ℕ) (F₀ g₀ : (Fin N → ℝ) → ℂ) (ρ : ℝ), Geo.SA kk F₀ → Geo.SA kk g₀ →
    Measurable F₀ → Measurable g₀ → (∀ u, g₀ u ≠ 0 → ‖F₀ u‖ ≤ ρ) →
    (∀ r : ℝ, 0 < r → IntegrableOn g₀ {u | r ≤ ‖F₀ u‖}) →
    ∃ w₀ : ℝ, 0 < w₀ ∧ Integrable (fun u => ‖F₀ u‖ ^ (w₀ - 1) * ‖g₀ u‖)

end SemialgMoments.K

end
