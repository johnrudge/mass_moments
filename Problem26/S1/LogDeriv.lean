module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GateSystem
public import Mathlib.Analysis.Calculus.TangentCone.Pi
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# S1, the log-derivative bound for prepared functions (paper, Lemma 8.4)

* `gate_line_deriv`: a `Gate` has bounded derivatives along coordinate lines of the open cube
  (it is `C^ω` on the closed cube, `Gate.smooth`).
* `ready_logderiv`: if `f` is `Ready` (zero, or `laur d · u` with a nonvanishing `Gate` unit `u`),
  then along the coordinate direction `i`, at points of the open cube with `u_i ≥ ε`,
  `|∂_i f| ≤ C_ε |f|` (logarithmic differentiation: `∂_i f = f · (d_i/u_i + ∂_i u/u)`).
-/

@[expose] public section
noncomputable section

namespace Problem26.S1

open OAI.NumberTheory.Transcendence Rect Set Filter Topology
open scoped ContDiff

variable {N : ℕ}

lemma uniqueDiffOn_tile : UniqueDiffOn ℝ (tile : Set (BoxSpace N)) :=
  UniqueDiffOn.univ_pi fun _ => uniqueDiffOn_Icc zero_lt_one

lemma hasDerivAt_line {u : BoxSpace N → ℝ} {w : BoxSpace N} (hu : DifferentiableAt ℝ u w)
    (i : Fin N) :
    HasDerivAt (fun s => u (Function.update w i s)) (fderiv ℝ u w (Pi.single i 1)) (w i) := by
  have hd : HasFDerivAt u (fderiv ℝ u w) (Function.update w i (w i)) := by
    simpa using hu.hasFDerivAt
  exact hd.comp_hasDerivAt _ (hasDerivAt_update ..)

lemma gate_line_deriv {u : BoxSpace N → ℝ} (hu : Gate u) :
    ∃ M, 0 ≤ M ∧ ∀ w ∈ (box : Set (BoxSpace N)), ∀ i,
      HasDerivAt (fun s => u (Function.update w i s)) (fderiv ℝ u w (Pi.single i 1)) (w i) ∧
      |fderiv ℝ u w (Pi.single i 1)| ≤ M := by
  have hs := hu.smooth
  have hc : ContinuousOn (fun x => fderivWithin ℝ u tile x) tile :=
    hs.continuousOn_fderivWithin uniqueDiffOn_tile (by simp)
  obtain ⟨M, hM⟩ := compact_tile.exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun w hw i => ?_⟩
  have hnhds : tile ∈ 𝓝 w := mem_of_superset (open_box.mem_nhds hw) box_tile
  have hdiff : DifferentiableAt ℝ u w :=
    (hs.contDiffAt hnhds).differentiableAt (by simp)
  refine ⟨hasDerivAt_line hdiff i, ?_⟩
  have he : fderivWithin ℝ u tile w = fderiv ℝ u w := fderivWithin_of_mem_nhds hnhds
  have h1 := (fderiv ℝ u w).le_opNorm (Pi.single i 1)
  have h2 : ‖(Pi.single i (1:ℝ) : BoxSpace N)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
    by_cases hk : k = i
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  have h3 : ‖fderiv ℝ u w‖ ≤ M := he ▸ hM w (box_tile hw)
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ u w (Pi.single i 1)‖ ≤ ‖fderiv ℝ u w‖ * ‖(Pi.single i (1:ℝ) : BoxSpace N)‖ := h1
    _ ≤ M * 1 := by gcongr; exact (norm_nonneg _).trans h3
    _ ≤ max M 0 := by simp

lemma laur_update (d : Fin N → ℤ) (w : BoxSpace N) (i : Fin N) (s : ℝ) :
    laur d (Function.update w i s) = s ^ d i * ∏ k ∈ Finset.univ.erase i, w k ^ d k := by
  unfold laur
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

lemma update_mem_box {w : BoxSpace N} (hw : w ∈ box) {i : Fin N} {s : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) : Function.update w i s ∈ box := by
  rw [mem_box]
  intro k
  by_cases hk : k = i
  · subst hk; simpa using hs
  · simpa [Function.update_of_ne hk] using mem_box.mp hw k

lemma eventually_update_mem_box {w : BoxSpace N} (hw : w ∈ box) (i : Fin N) :
    ∀ᶠ s in 𝓝 (w i), Function.update w i s ∈ box :=
  Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (mem_box.mp hw i)) fun _ hs => update_mem_box hw hs

/-- **Log-derivative bound** for prepared functions. -/
theorem ready_logderiv {f : BoxSpace N → ℝ} (hf : Ready f) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ w ∈ (box : Set (BoxSpace N)), ∀ i, ε ≤ w i →
      ∃ d, HasDerivAt (fun s => f (Function.update w i s)) d (w i) ∧ |d| ≤ C * |f w| := by
  rcases hf with h0 | ⟨d, u, hu, hun, he⟩
  · refine ⟨0, le_rfl, fun w hw i _ => ⟨0, ?_, by simp⟩⟩
    refine (hasDerivAt_const (w i) (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_update_mem_box hw i] with s hs
    exact h0 _ hs
  obtain ⟨M, hM0, hM⟩ := gate_line_deriv hu
  obtain ⟨κ, hκ, hκu⟩ := hu.lower hun
  refine ⟨(∑ k, |(d k : ℝ)|) / ε + M / κ, ?_, ?_⟩
  · positivity
  intro w hw i hwi
  set c := ∏ k ∈ Finset.univ.erase i, w k ^ d k
  have hwi0 : 0 < w i := box_pos hw i
  obtain ⟨hud, hub⟩ := hM w hw i
  set u' := fderiv ℝ u w (Pi.single i 1)
  -- derivative of `s ↦ s^{d i} * c * u(update w i s)`
  have hz : HasDerivAt (fun s : ℝ => s ^ d i) ((d i : ℝ) * w i ^ (d i - 1)) (w i) :=
    hasDerivAt_zpow (d i) (w i) (.inl hwi0.ne')
  have hprod := (hz.mul_const c).mul hud
  set D := (d i : ℝ) * w i ^ (d i - 1) * c * u w + w i ^ d i * c * u'
  have hD : HasDerivAt (fun s => f (Function.update w i s)) D (w i) := by
    refine hprod.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards [eventually_update_mem_box hw i] with s hs
      rw [he _ hs, laur_update]
      simp only [Pi.mul_apply, c]
    · simp [D]
  refine ⟨D, hD, ?_⟩
  -- `D = f w * (d i / w i + u'/u w)`
  have hfw : f w = w i ^ d i * c * u w := by
    have h0 := laur_update d w i (w i)
    rw [Function.update_eq_self] at h0
    rw [he w hw, h0]
  have huw : u w ≠ 0 := hun w (box_tile hw)
  have hD' : D = f w * ((d i : ℝ) / w i + u' / u w) := by
    simp only [D, hfw]
    rw [zpow_sub_one₀ hwi0.ne']
    field_simp
  rw [hD', abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hκ' : κ ≤ |u w| := hκu w (box_tile hw)
  have h1 : |(d i : ℝ) / w i| ≤ (∑ k, |(d k : ℝ)|) / ε := by
    rw [abs_div, abs_of_pos hwi0]
    calc |(d i : ℝ)| / w i ≤ |(d i : ℝ)| / ε := div_le_div_of_nonneg_left (abs_nonneg _) hε hwi
      _ ≤ (∑ k, |(d k : ℝ)|) / ε := by
        gcongr
        exact Finset.single_le_sum (f := fun k => |(d k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
  have h2 : |u' / u w| ≤ M / κ := by
    rw [abs_div]
    exact div_le_div₀ hM0 hub hκ hκ'
  calc |(d i : ℝ) / w i + u' / u w| ≤ |(d i : ℝ) / w i| + |u' / u w| := abs_add_le _ _
    _ ≤ (∑ k, |(d k : ℝ)|) / ε + M / κ := add_le_add h1 h2

end Problem26.S1
