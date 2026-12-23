module

public import Problem26.ThmZ.OneChart
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZMono

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.OneChart`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo
open_orig OAI.NumberTheory.Transcendence.Rect

variable {N : ℕ}

/-- One chart in prepared monomial × unit form. Proved: `monoUnit` (`MonoUnitProof.lean`). -/
def MonoUnit (N : ℕ) : Prop :=
  ∀ (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) (w₀ : ℝ), 0 ≤ a → Gate u → Gate v →
    (∀ y ∈ tile, 0 < u y) → (∀ y ∈ tile, v y ≠ 0) →
    (∃ U, SA kk U ∧ EqOn u U box) → (∃ V, SA kk V ∧ EqOn v V box) → 0 < w₀ →
    IntegrableOn (fun y => mono (cexp a b w₀) y * Kf u v w₀ y) box →
    PeriodRep w₀ (fun w => ((∫ y in box, mono (cexp a b w) y * Kf u v w y : ℝ) : ℂ))

lemma sa_laur (d : Fin N → ℤ) : SA kk (laur d) := by
  unfold laur
  sadef

theorem oneChartGen_of_monoUnit (h : MonoUnit N) : OneChartGen N := by
  intro T H C w₀ hT hH hTC hT' hH' hw₀ hint
  obtain ⟨T', hT'sa, hT'e⟩ := hT'
  obtain ⟨H', hH'sa, hH'e⟩ := hH'
  rcases hT with hT0 | ⟨a, u, hu, hun, hTu⟩
  · refine PeriodRep.zero.congr fun w hw => ?_
    rw [integral_zero_of fun y hy => by rw [hT0 y hy, Real.zero_rpow (by linarith), zero_mul]]
    simp
  rcases hH with hH0 | ⟨b, v, hv, hvn, hHv⟩
  · refine PeriodRep.zero.congr fun w hw => ?_
    rw [integral_zero_of fun y hy => by rw [hH0 y hy, mul_zero]]
    simp
  -- `u > 0` on the closed cube
  have upos : ∀ y ∈ tile, 0 < u y := by
    rcases sign_or connected_tile.isPreconnected hu.cont hun with hp | hn
    · exact hp
    · exfalso
      have h1 := (hTC _ half_box).1
      rw [hTu _ half_box] at h1
      have h2 := hn _ (box_tile half_box)
      nlinarith [laur_pos a (half_box (n := N))]
  -- `a ≥ 0` since `T` is bounded
  have ha : 0 ≤ a := by
    by_contra hd
    have hp := (show Order a T from ⟨u, hu, hun, hTu⟩).pole hd
    exact hp.unbdd C fun y hy => by rw [abs_of_nonneg (hTC y hy).1]; exact (hTC y hy).2
  have hid : ∀ w : ℝ, ∀ y ∈ (box : Set (BoxSpace N)),
      T y ^ w * H y = mono (cexp a b w) y * Kf u v w y := by
    intro w y hy
    rw [hTu y hy, hHv y hy]
    exact rpow_laur_identity hy (upos y (box_tile hy)).le w
  have hU : ∃ U, SA kk U ∧ EqOn u U box := by
    have hl := sa_laur a
    refine ⟨fun y => T' y / laur a y, by sadef, fun y hy => ?_⟩
    simp only
    rw [← hT'e hy, hTu y hy, mul_div_cancel_left₀ _ (laur_pos a hy).ne']
  have hV : ∃ V, SA kk V ∧ EqOn v V box := by
    have hl := sa_laur b
    refine ⟨fun y => H' y / laur b y, by sadef, fun y hy => ?_⟩
    simp only
    rw [← hH'e hy, hHv y hy, mul_div_cancel_left₀ _ (laur_pos b hy).ne']
  refine (h a b u v w₀ ha hu hv upos hvn hU hV hw₀
    (hint.congr_fun (hid w₀) open_box.measurableSet)).congr fun w _ => ?_
  rw [setIntegral_congr_fun open_box.measurableSet (hid w)]

end SemialgMoments.K.ThmZ
