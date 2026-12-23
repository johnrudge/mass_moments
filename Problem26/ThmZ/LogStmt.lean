module

public import Problem26.ThmZ.OneChart

/-!
# Statements about logarithms and tame integrals

* `LogPeriodClaim`: integrals with powers of logarithms are periods (paper, Lemma 7.4). Proved:
  `logPeriodClaim` (`LogPeriod.lean`). Used in `Tame.lean`.
* `TameClaim N`: the tame case (compare the paper, Lemma 7.5). Proved: `tameClaim` (`Tame.lean`).
  Used in `Reduce.lean`.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo

/-- `∫_box (log m)^k h` is a period for SA `m > 0` and SA `h`. -/
def LogPeriodClaim : Prop :=
  ∀ (N k : ℕ) (m h : BoxSpace N → ℝ), SA ∅ m → SA ∅ h → (∀ x ∈ (box : Set (BoxSpace N)), 0 < m x) →
    IntegrableOn (fun x => Real.log (m x) ^ k * h x) box →
    ((∫ x in box, Real.log (m x) ^ k * h x : ℝ) : ℂ) ∈ KZ.periodRing

/-- Tame integrals (all exponents `b ≥ 0`) admit a period representation. -/
def TameClaim (N : ℕ) : Prop :=
  ∀ (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) (w₀ : ℝ), 0 ≤ a → 0 ≤ b →
    ContinuousOn u tile → ContinuousOn v tile → (∀ y ∈ tile, 0 < u y) →
    (∃ U, SA ∅ U ∧ EqOn u U box) → (∃ V, SA ∅ V ∧ EqOn v V box) → 0 < w₀ →
    PeriodRep w₀ (fun w => ((∫ y in box, mono (cexp a b w) y * Kf u v w y : ℝ) : ℂ))

end Problem26.ThmZ
