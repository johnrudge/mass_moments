module

public import Problem26.ThmZ.LogStmt
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZOneChart

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.LogStmt`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo
open_orig OAI.NumberTheory.Transcendence.Rect

/-- `∫_box (log m)^k h` is a period for SA `m > 0` and SA `h`. -/
def LogPeriodClaim : Prop :=
  ∀ (N k : ℕ) (m h : BoxSpace N → ℝ), SA kk m → SA kk h → (∀ x ∈ (box : Set (BoxSpace N)), 0 < m x) →
    IntegrableOn (fun x => Real.log (m x) ^ k * h x) box →
    ((∫ x in box, Real.log (m x) ^ k * h x : ℝ) : ℂ) ∈ (periodRing KR)

/-- Tame integrals (all exponents `b ≥ 0`) admit a period representation. -/
def TameClaim (N : ℕ) : Prop :=
  ∀ (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) (w₀ : ℝ), 0 ≤ a → 0 ≤ b →
    ContinuousOn u tile → ContinuousOn v tile → (∀ y ∈ tile, 0 < u y) →
    (∃ U, SA kk U ∧ EqOn u U box) → (∃ V, SA kk V ∧ EqOn v V box) → 0 < w₀ →
    PeriodRep w₀ (fun w => ((∫ y in box, mono (cexp a b w) y * Kf u v w y : ℝ) : ℂ))

end SemialgMoments.K.ThmZ
