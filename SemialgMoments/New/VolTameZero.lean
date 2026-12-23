module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The zero set of a real-analytic function

`AnalyticAt.eventually_zero_or_null`: a function on `ℝ^r` which is analytic at `t₀` vanishes near
`t₀`, or its zero set is a null set near `t₀`.
-/

open MeasureTheory Set Filter Topology

public section

namespace SemialgMoments.VolTame

variable {r : ℕ}

/-- If `f` is analytic on a ball about `a` and `f a ≠ 0`, the zero set is null in a smaller ball. -/
theorem null_of_ne {f : (Fin r → ℝ) → ℝ} {a : Fin r → ℝ} {R : ℝ}
    (hf : AnalyticOnNhd ℝ f (Metric.ball a R)) (ha : f a ≠ 0) (hR : 0 < R) :
    volume (Metric.ball a (R / 2) ∩ {x | f x = 0}) = 0 := by
  let W : Set (ℝ × (Fin r → ℝ)) := {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Metric.ball (0 : Fin r → ℝ) R}
  have hWo : IsOpen W := isOpen_Ioo.prod Metric.isOpen_ball
  have hmem : ∀ q ∈ W, a + q.1 • q.2 ∈ Metric.ball a R := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    rw [mem_ball_zero_iff] at hx
    nlinarith [ht.2, norm_nonneg x, ht.1]
  let S : Set (ℝ × (Fin r → ℝ)) := W ∩ {q | f (a + q.1 • q.2) = 0}
  have hSm : MeasurableSet S := by
    have hc : ContinuousOn (fun q : ℝ × (Fin r → ℝ) => f (a + q.1 • q.2)) W :=
      hf.continuousOn.comp (by fun_prop) hmem
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hc _ (isClosed_singleton (x := (0 : ℝ)))
    have : S = u ∩ W := by
      rw [← hu', inter_comm]; rfl
    rw [this]; exact hu.measurableSet.inter hWo.measurableSet
  have hae : ∀ᵐ t : ℝ, ∀ᵐ x : Fin r → ℝ, (t, x) ∉ S := by
    rw [Measure.ae_ae_comm hSm.compl]
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.ball (0 : Fin r → ℝ) R
    · -- one variable
      let g : ℝ → ℝ := fun t => f (a + t • x)
      have hg : AnalyticOnNhd ℝ g (Icc 0 1) := by
        intro t ht
        have h1 : a + t • x ∈ Metric.ball a R := by
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          rw [mem_ball_zero_iff] at hx
          nlinarith [ht.2, norm_nonneg x, ht.1]
        have h2 : AnalyticAt ℝ (fun t : ℝ => a + t • x) t := by fun_prop
        exact (hf _ h1).comp_of_eq h2 rfl
      have h3 := (hg.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc).resolve_left
        fun h => ha (by simpa [g] using h (left_mem_Icc.2 zero_le_one))
      have h4 : (Icc (0 : ℝ) 1 ∩ {t | g t = 0}).Finite := by
        have h5 := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin h3
        exact h5.subset fun t ht => ⟨ht.1, fun h6 => h6 ht.2⟩
      rw [ae_iff]
      refine measure_mono_null (fun t ht => ?_) (h4.measure_zero volume)
      simp only [mem_ofPred_eq, not_not] at ht
      exact ⟨Ioo_subset_Icc_self ht.1.1, ht.2⟩
    · exact Eventually.of_forall fun t ht => hx ht.1.2
  obtain ⟨t, ht, hx⟩ : ∃ t ∈ Ioo (1 / 2 : ℝ) 1, ∀ᵐ x : Fin r → ℝ, (t, x) ∉ S := by
    have h1 : ∃ᵐ t : ℝ, t ∈ Ioo (1 / 2 : ℝ) 1 := by
      rw [frequently_ae_mem_iff, Real.volume_Ioo]; norm_num
    exact (h1.and_eventually hae).exists
  have ht0 : 0 < t := by linarith [ht.1]
  have h1 := ((volume.quasiMeasurePreserving_smul (inv_ne_zero ht0.ne')).comp
    (measurePreserving_add_left volume (-a)).quasiMeasurePreserving).ae hx
  rw [← compl_compl (Metric.ball a (R / 2) ∩ _), ← mem_ae_iff]
  filter_upwards [h1] with x hx' hxm
  refine hx' ⟨⟨⟨ht0, ht.2⟩, ?_⟩, ?_⟩
  · have h2 := hxm.1
    rw [mem_ball_iff_norm] at h2
    rw [mem_ball_zero_iff]
    change ‖t⁻¹ • (-a + x)‖ < R
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0, neg_add_eq_sub, inv_mul_lt_iff₀ ht0]
    nlinarith [ht.1]
  · change f (a + t • t⁻¹ • (-a + x)) = 0
    rw [smul_inv_smul₀ ht0.ne', add_neg_cancel_left]
    exact hxm.2

/-- A real-analytic function vanishes near `t₀`, or its zero set is null near `t₀`. -/
theorem eventually_zero_or_null {f : (Fin r → ℝ) → ℝ} {t₀ : Fin r → ℝ} (hf : AnalyticAt ℝ f t₀) :
    (∀ᶠ t in 𝓝 t₀, f t = 0) ∨ ∃ U ∈ 𝓝 t₀, volume (U ∩ {t | f t = 0}) = 0 := by
  rw [or_iff_not_imp_left]
  intro h
  obtain ⟨R, hR, hR'⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Metric.ball t₀ (R / 8), f a ≠ 0 := by
    by_contra! hc
    exact h (Metric.eventually_nhds_iff_ball.2 ⟨R / 8, by positivity, hc⟩)
  have h1 : AnalyticOnNhd ℝ f (Metric.ball a (R / 2)) := fun x hx =>
    hR' x (Metric.ball_subset_ball' (by linarith [Metric.mem_ball.1 ha]) hx)
  refine ⟨Metric.ball t₀ (R / 8), Metric.ball_mem_nhds _ (by positivity),
    measure_mono_null (inter_subset_inter_left _ ?_) (null_of_ne h1 hfa (by positivity))⟩
  exact Metric.ball_subset_ball' (by
    have := Metric.mem_ball'.1 ha; linarith)

end SemialgMoments.VolTame

end
