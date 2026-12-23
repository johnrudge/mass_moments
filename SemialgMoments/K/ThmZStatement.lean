module

public import Problem26.ThmZ.Statement
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZRep
public import SemialgMoments.K.RectCylinder

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.Statement`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set

/-- **Theorem Z** (the last assertion of Theorem 6.5 of the cube paper), as in `Problem26.ZGen` but with
OAI's period ring. Proved: `zGen` (`ThmZ/Main.lean`). -/
def ZGen : Prop :=
  ∀ (N : ℕ) (t : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → ℂ) (C w₀ : ℝ) (A : ℝ → ℂ) (L : ℂ),
    Geo.SA kk t → Geo.SA kk g → (∀ u, 0 ≤ t u ∧ t u ≤ C) → 0 < w₀ →
    Integrable (fun u => t u ^ w₀ * ‖g u‖) →
    AnalyticOnNhd ℝ A (Set.Ioi 0) →
    (∀ w, w₀ ≤ w → A w = ∫ u, ((t u ^ w : ℝ) : ℂ) * g u) →
    Tendsto (fun w : ℝ => (w : ℂ) * A w) (𝓝[>] 0) (𝓝 L) → L ∈ (periodRing KR)

/-- Stronger form in dimension `N`: `w ↦ ∫ t^w g` has a rational-analytic period representation
on `[w₀, ∞)` (`PeriodRep`). -/
def ZRep (N : ℕ) : Prop :=
  ∀ (t : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → ℂ) (C w₀ : ℝ),
    Geo.SA kk t → Geo.SA kk g → (∀ u, 0 ≤ t u ∧ t u ≤ C) → 0 < w₀ →
    Integrable (fun u => t u ^ w₀ * ‖g u‖) →
    PeriodRep w₀ (fun w => ∫ u, ((t u ^ w : ℝ) : ℂ) * g u)

theorem zGen_of_zRep (h : ∀ N, ZRep N) : ZGen := by
  intro N t g C w₀ A L ht hg htC hw₀ hint hA hAI hL
  exact (h N t g C w₀ ht hg htC hw₀ hint).mem_of_tendsto hw₀ hA hAI hL

open_orig OAI.NumberTheory.Transcendence.Rect in
/-- Real version on the open unit cube. -/
def BoxRep (N : ℕ) : Prop :=
  ∀ (t g : BoxSpace N → ℝ) (C w₀ : ℝ), Geo.SA kk t → Geo.SA kk g →
    (∀ y ∈ box, 0 ≤ t y ∧ t y ≤ C) → 0 < w₀ →
    IntegrableOn (fun y => t y ^ w₀ * g y) box →
    PeriodRep w₀ (fun w => ((∫ y in box, t y ^ w * g y : ℝ) : ℂ))

open_orig OAI.NumberTheory.Transcendence.Rect in
/-- **One-chart lemma**: prepared data on the open unit cube. -/
def OneChartGen (N : ℕ) : Prop :=
  ∀ (T H : BoxSpace N → ℝ) (C w₀ : ℝ), Ready T → Ready H → (∀ y ∈ box, 0 ≤ T y ∧ T y ≤ C) →
    (∃ T', Geo.SA kk T' ∧ EqOn T T' box) → (∃ H', Geo.SA kk H' ∧ EqOn H H' box) → 0 < w₀ →
    IntegrableOn (fun y => T y ^ w₀ * H y) box →
    PeriodRep w₀ (fun w => ((∫ y in box, T y ^ w * H y : ℝ) : ℂ))

end SemialgMoments.K.ThmZ
