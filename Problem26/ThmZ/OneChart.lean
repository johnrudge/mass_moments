module

public import Problem26.ThmZ.Core

/-!
# The one-chart lemma from an explicit monomial × unit statement

`oneChartGen_of_monoUnit : MonoUnit N → OneChartGen N`. Unpacks `Ready`: the zero cases give `0`;
otherwise `T = laur a · u`, `H = laur b · v` with Gate units, `u > 0` on the closed cube, and
`a ≥ 0` because `T ≤ C` (a negative exponent would be a pole, `Order.pole`). On the cube
`T^w H = mono (w a + b) · u^w v`.

`MonoUnit N` is proved in `MonoUnitProof.lean`, by integration by parts down to tame integrals.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo

variable {N : ℕ}

/-- One chart in prepared monomial × unit form. Proved: `monoUnit` (`MonoUnitProof.lean`). -/
def MonoUnit (N : ℕ) : Prop :=
  ∀ (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) (w₀ : ℝ), 0 ≤ a → Gate u → Gate v →
    (∀ y ∈ tile, 0 < u y) → (∀ y ∈ tile, v y ≠ 0) →
    (∃ U, SA ∅ U ∧ EqOn u U box) → (∃ V, SA ∅ V ∧ EqOn v V box) → 0 < w₀ →
    IntegrableOn (fun y => mono (cexp a b w₀) y * Kf u v w₀ y) box →
    PeriodRep w₀ (fun w => ((∫ y in box, mono (cexp a b w) y * Kf u v w y : ℝ) : ℂ))

lemma laur_eq_prod_rpow (d : Fin N → ℤ) (y : BoxSpace N) :
    laur d y = ∏ i, y i ^ ((d i : ℝ)) := by
  unfold laur
  exact Finset.prod_congr rfl fun i _ => (Real.rpow_intCast _ _).symm

lemma rpow_laur_identity {a b : Fin N → ℤ} {u v : BoxSpace N → ℝ} {y : BoxSpace N}
    (hy : y ∈ box) (hu : 0 ≤ u y) (w : ℝ) :
    (laur a y * u y) ^ w * (laur b y * v y) = mono (cexp a b w) y * Kf u v w y := by
  rw [Real.mul_rpow (laur_pos a hy).le hu, laur_eq_prod_rpow a, laur_eq_prod_rpow b,
    ← Real.finsetProd_rpow _ _ (fun i _ => (Real.rpow_pos_of_pos (box_pos hy i) _).le)]
  unfold mono cexp Kf
  have h : (∏ i, (y i ^ (a i : ℝ)) ^ w) * ∏ i, y i ^ (b i : ℝ) =
      ∏ i, y i ^ (w * a i + b i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (box_pos hy i).le, ← Real.rpow_add (box_pos hy i)]
    ring_nf
  rw [← h]
  ring

lemma sa_laur (d : Fin N → ℤ) : SA ∅ (laur d) := by
  unfold laur
  sadef

lemma integral_zero_of {f : BoxSpace N → ℝ} (h : ∀ y ∈ (box : Set (BoxSpace N)), f y = 0) :
    ∫ y in box, f y = 0 := by
  rw [setIntegral_congr_fun open_box.measurableSet h]
  simp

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
  have hU : ∃ U, SA ∅ U ∧ EqOn u U box := by
    have hl := sa_laur a
    refine ⟨fun y => T' y / laur a y, by sadef, fun y hy => ?_⟩
    simp only
    rw [← hT'e hy, hTu y hy, mul_div_cancel_left₀ _ (laur_pos a hy).ne']
  have hV : ∃ V, SA ∅ V ∧ EqOn v V box := by
    have hl := sa_laur b
    refine ⟨fun y => H' y / laur b y, by sadef, fun y hy => ?_⟩
    simp only
    rw [← hH'e hy, hHv y hy, mul_div_cancel_left₀ _ (laur_pos b hy).ne']
  refine (h a b u v w₀ ha hu hv upos hvn hU hV hw₀
    (hint.congr_fun (hid w₀) open_box.measurableSet)).congr fun w _ => ?_
  rw [setIntegral_congr_fun open_box.measurableSet (hid w)]

end Problem26.ThmZ
