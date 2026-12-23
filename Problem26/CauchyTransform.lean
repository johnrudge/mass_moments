module

public import Problem26.Claims
public import Problem26.Dbar
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# C1a, C1b: the Cauchy transform of `f_*(dx|_Q)` (paper, Section 4; Mathlib only)

The labels C1a, C1b and C1c (`Problem26.DbarUnique`) name the three ingredients of the sector
identity C1, which is proved in `Problem26.LayerC1`.

* `phiReal_stronglyMeasurable`, `phiReal_integrableOn` (paper, Lemma 4.1): `Φ_real` is measurable
  and locally integrable on `ℂ` (Tonelli, `‖s‖⁻¹ ∈ L¹_loc(ℂ)`).
* `integral_dbar_mul_inv_sub` (C1a, one point): `∫ (∂X/∂s̄)(s) / (s − z) dA(s) = −π X(z)` for
  `X ∈ C_c^∞(ℂ)` (polar coordinates around `z`). This is the Cauchy–Pompeiu formula, (4.4) in the
  paper, which is not in Mathlib.
* `integral_phiReal_mul_dbar` (C1a; paper, Lemma 4.2): `∫ Φ_real · ∂X/∂s̄ dA = −π ∫_Q X(f(x)) dx`
  (Fubini).
* `phiReal_eq_inv_of_far` (C1b; paper, Lemma 4.3): if all moments vanish, `Φ_real(s) = 1/s` for
  `|s| > sup_Q |f|`.
-/

open MeasureTheory MvPolynomial Filter Topology Set

@[expose] public section

namespace Problem26

section Helpers

variable {n : ℕ}

theorem continuous_evC (f : MvPolynomial (Fin n) ℂ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval (fun i => (x i : ℂ)) f) :=
  (MvPolynomial.continuous_eval f).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

theorem measurable_inv_sub_evC (f : MvPolynomial (Fin n) ℂ) :
    Measurable (fun p : ℂ × (Fin n → ℝ) =>
      (p.1 - MvPolynomial.eval (fun i => (p.2 i : ℂ)) f)⁻¹) :=
  (measurable_fst.sub ((continuous_evC f).measurable.comp measurable_snd)).inv

instance isFiniteMeasure_restrict_cube : IsFiniteMeasure (volume.restrict (Icc (0 : Fin n → ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

theorem volume_cube : volume (Icc (0 : Fin n → ℝ) 1) = 1 := by
  simp [Real.volume_Icc_pi]

end Helpers

/-! ## 1. Measurability -/

theorem phiReal_stronglyMeasurable {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    StronglyMeasurable (PhiReal f) :=
  (measurable_inv_sub_evC f).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (0 : Fin n → ℝ) 1))

/-! ## 2. Local integrability -/

/-- `‖p‖⁻¹` is integrable on balls of `ℂ`. -/
theorem integrableOn_norm_inv_ball (r : ℝ) :
    IntegrableOn (fun p : ℂ => ‖p‖⁻¹) (Metric.ball 0 r) := by
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1)
    (by simp [Complex.finrank_real_complex]) (by simp [Complex.finrank_real_complex])
    (ae_of_all _ fun x => ?_) (measurable_norm.inv).aestronglyMeasurable
  simp [Real.rpow_neg_one]

/-- The kernel `1_{B(0,r)} ‖p‖⁻¹`. -/
noncomputable def kerBall (r : ℝ) : ℂ → ℝ := (Metric.ball (0 : ℂ) r).indicator (fun p => ‖p‖⁻¹)

theorem integrable_kerBall (r : ℝ) : Integrable (kerBall r) :=
  (integrableOn_norm_inv_ball r).integrable_indicator measurableSet_ball

theorem kerBall_nonneg (r : ℝ) (p : ℂ) : 0 ≤ kerBall r p := by
  unfold kerBall; by_cases h : p ∈ Metric.ball (0 : ℂ) r <;> simp [h]

theorem norm_inv_sub_le_kerBall {K : Set ℂ} {R0 M : ℝ} (hK : K ⊆ Metric.closedBall 0 R0)
    {z : ℂ} (hz : ‖z‖ ≤ M) {s : ℂ} (hs : s ∈ K) :
    ‖(s - z)⁻¹‖ ≤ kerBall (R0 + M + 1) (s - z) := by
  have h1 : ‖s‖ ≤ R0 := by simpa using hK hs
  have : s - z ∈ Metric.ball (0 : ℂ) (R0 + M + 1) := by
    rw [mem_ball_zero_iff]
    calc ‖s - z‖ ≤ ‖s‖ + ‖z‖ := norm_sub_le _ _
      _ < R0 + M + 1 := by linarith
  simp [kerBall, this]

theorem integrableOn_inv_sub {K : Set ℂ} {R0 M : ℝ} (hK : K ⊆ Metric.closedBall 0 R0)
    (hKm : MeasurableSet K) {z : ℂ} (hz : ‖z‖ ≤ M) :
    IntegrableOn (fun s => (s - z)⁻¹) K := by
  refine Integrable.mono' ((integrable_kerBall (R0 + M + 1)).comp_sub_right z).integrableOn
    ((measurable_id.sub_const z).inv).aestronglyMeasurable ?_
  exact (ae_restrict_iff' hKm).2 (ae_of_all _ fun s hs => norm_inv_sub_le_kerBall hK hz hs)

theorem integral_norm_inv_sub_le {K : Set ℂ} {R0 M : ℝ} (hK : K ⊆ Metric.closedBall 0 R0)
    (hKm : MeasurableSet K) {z : ℂ} (hz : ‖z‖ ≤ M) :
    ∫ s in K, ‖(s - z)⁻¹‖ ≤ ∫ p, kerBall (R0 + M + 1) p := by
  have hint := (integrable_kerBall (R0 + M + 1)).comp_sub_right z
  calc ∫ s in K, ‖(s - z)⁻¹‖ ≤ ∫ s in K, kerBall (R0 + M + 1) (s - z) :=
        setIntegral_mono_on (integrableOn_inv_sub hK hKm hz).norm hint.integrableOn hKm
          fun s hs => norm_inv_sub_le_kerBall hK hz hs
    _ ≤ ∫ s, kerBall (R0 + M + 1) (s - z) :=
        setIntegral_le_integral hint (ae_of_all _ fun s => kerBall_nonneg _ _)
    _ = ∫ p, kerBall (R0 + M + 1) p := integral_sub_right_eq_self _ z

/-- Joint integrability of `(s, x) ↦ (s − f(x))⁻¹` on `K × Q`, `K` compact. -/
theorem integrable_inv_sub_prod {n : ℕ} (f : MvPolynomial (Fin n) ℂ) {K : Set ℂ}
    (hK : IsCompact K) :
    Integrable (fun p : ℂ × (Fin n → ℝ) => (p.1 - MvPolynomial.eval (fun i => (p.2 i : ℂ)) f)⁻¹)
      ((volume.restrict K).prod (volume.restrict (Icc (0 : Fin n → ℝ) 1))) := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_evC f).continuousOn (s := Icc (0 : Fin n → ℝ) 1)
  have hKm := hK.measurableSet
  have hmeas := measurable_inv_sub_evC f
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact integrableOn_inv_sub hR0 hKm (hM x hx)
  · refine Integrable.mono' (integrable_const (∫ p, kerBall (R0 + M + 1) p)) ?_ ?_
    · exact (hmeas.norm.stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict K)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact integral_norm_inv_sub_le hR0 hKm (hM x hx)

theorem phiReal_integrableOn {n : ℕ} (f : MvPolynomial (Fin n) ℂ) {K : Set ℂ} (hK : IsCompact K) :
    IntegrableOn (PhiReal f) K :=
  (integrable_inv_sub_prod f hK).integral_prod_left

/-! ## Helpers on `dbar` -/

theorem continuous_fderiv_of_testFn {X : ℂ → ℂ} (hX : ContDiff ℝ (⊤ : ℕ∞) X) :
    Continuous (fderiv ℝ X) :=
  hX.continuous_fderiv (by simp)

theorem continuous_dbar {X : ℂ → ℂ} (hX : ContDiff ℝ (⊤ : ℕ∞) X) : Continuous (dbar X) := by
  have hD := continuous_fderiv_of_testFn hX
  unfold dbar
  exact ((hD.clm_apply continuous_const).add
    (continuous_const.mul (hD.clm_apply continuous_const))).div_const _

theorem hasCompactSupport_dbar {X : ℂ → ℂ} (hc : HasCompactSupport X) :
    HasCompactSupport (dbar X) := by
  have := (hc.fderiv ℝ).comp_left
    (g := fun L : ℂ →L[ℝ] ℂ => (L 1 + Complex.I * L Complex.I) / 2) (by simp)
  exact this

/-! ## 3. C1a at one point -/

section OnePoint

/-- `u θ = e^{iθ}`. -/
noncomputable def uθ (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + Real.sin θ * Complex.I
/-- `v θ = i e^{iθ}`. -/
noncomputable def vθ (θ : ℝ) : ℂ := -(Real.sin θ : ℂ) + Real.cos θ * Complex.I

theorem uθ_eq_exp (θ : ℝ) : uθ θ = Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; rfl

theorem norm_uθ (θ : ℝ) : ‖uθ θ‖ = 1 := by
  rw [uθ_eq_exp, Complex.norm_exp_ofReal_mul_I]

theorem vθ_eq (θ : ℝ) : vθ θ = Complex.I * uθ θ := by
  unfold vθ uθ; ring_nf; rw [Complex.I_sq]; ring

theorem norm_vθ (θ : ℝ) : ‖vθ θ‖ = 1 := by
  rw [vθ_eq, norm_mul, norm_uθ]; simp

theorem continuous_uθ : Continuous uθ := by
  unfold uθ; fun_prop

theorem continuous_vθ : Continuous vθ := by
  unfold vθ; fun_prop

theorem hasDerivAt_uθ (θ : ℝ) : HasDerivAt uθ (vθ θ) θ := by
  have := (Real.hasDerivAt_cos θ).ofReal_comp.add
    ((Real.hasDerivAt_sin θ).ofReal_comp.mul_const Complex.I)
  convert this using 1 <;> first | rfl | (unfold vθ; push_cast; ring)

theorem uθ_pi : uθ Real.pi = uθ (-Real.pi) := by
  simp [uθ]

variable {X : ℂ → ℂ} (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hc : HasCompactSupport X) (z : ℂ)
include hX

theorem hasDerivAt_radial (θ r : ℝ) :
    HasDerivAt (fun r : ℝ => X (z + r * uθ θ)) (fderiv ℝ X (z + r * uθ θ) (uθ θ)) r := by
  have h1 : HasDerivAt (fun r : ℝ => z + (r : ℂ) * uθ θ) (uθ θ) r := by
    simpa using ((hasDerivAt_id r).ofReal_comp.mul_const (uθ θ)).const_add z
  exact ((hX.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r h1

theorem hasDerivAt_angular (r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => X (z + r * uθ θ))
      ((r : ℂ) * fderiv ℝ X (z + r * uθ θ) (vθ θ)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => z + (r : ℂ) * uθ θ) ((r : ℂ) * vθ θ) θ :=
    ((hasDerivAt_uθ θ).const_mul (r : ℂ)).const_add z
  have := ((hX.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt θ h1
  rw [show ((r : ℂ) * vθ θ) = (r : ℝ) • vθ θ from (Complex.real_smul ..).symm, map_smul,
    Complex.real_smul] at this
  exact this

omit hX in
include hc in
theorem exists_radius : ∃ R1 : ℝ, 0 ≤ R1 ∧ ∀ (r θ : ℝ), R1 < r →
    X (z + r * uθ θ) = 0 ∧ fderiv ℝ X (z + r * uθ θ) = 0 := by
  obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨|R0| + ‖z‖, by positivity, fun r θ hr => ?_⟩
  have hr0 : 0 ≤ r := le_trans (by positivity) hr.le
  have hnot : z + r * uθ θ ∉ tsupport X := by
    intro h
    have h1 : ‖z + r * uθ θ‖ ≤ R0 := by simpa using hR0 h
    have h2 : ‖(r : ℂ) * uθ θ‖ = r := by
      rw [norm_mul, norm_uθ, Complex.norm_real, Real.norm_of_nonneg hr0, mul_one]
    have h3 : ‖(r : ℂ) * uθ θ‖ ≤ ‖z + r * uθ θ‖ + ‖z‖ := by
      calc ‖(r : ℂ) * uθ θ‖ = ‖(z + r * uθ θ) - z‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have := le_abs_self R0
    linarith
  refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_⟩
  by_contra h
  exact hnot (support_fderiv_subset ℝ (Function.mem_support.2 h))

include hc in
theorem integrableOn_target {w : ℝ → ℂ} (hw : Continuous w) (hw1 : ∀ θ, ‖w θ‖ ≤ 1) :
    IntegrableOn (fun q : ℝ × ℝ => fderiv ℝ X (z + q.1 * uθ q.2) (w q.2))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  obtain ⟨R1, hR1, hR⟩ := exists_radius hc z
  obtain ⟨C, hC⟩ := (continuous_fderiv_of_testFn hX).bounded_above_of_compact_support (hc.fderiv ℝ)
  have hcont : Continuous (fun q : ℝ × ℝ => fderiv ℝ X (z + q.1 * uθ q.2) (w q.2)) :=
    ((continuous_fderiv_of_testFn hX).comp (continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_fst).mul (continuous_uθ.comp continuous_snd)))).clm_apply
      (hw.comp continuous_snd)
  have hS : IntegrableOn (fun q : ℝ × ℝ => fderiv ℝ X (z + q.1 * uθ q.2) (w q.2))
      (Ioc 0 R1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine Measure.integrableOn_of_bounded (M := C) ?_ hcont.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    · calc ‖fderiv ℝ X (z + q.1 * uθ q.2) (w q.2)‖
          ≤ ‖fderiv ℝ X (z + q.1 * uθ q.2)‖ * ‖w q.2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * 1 := mul_le_mul (hC _) (hw1 _) (norm_nonneg _) (le_trans (norm_nonneg _) (hC 0))
        _ = C := mul_one C
  refine hS.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hnot⟩
  have : R1 < r := by
    by_contra h
    exact hnot ⟨⟨hr, not_lt.1 h⟩, hθ⟩
  simp [(hR r θ this).2]

include hc in
theorem integral_radial (θ : ℝ) :
    ∫ r in Ioi (0 : ℝ), fderiv ℝ X (z + r * uθ θ) (uθ θ) = -X z := by
  obtain ⟨R1, hR1, hR⟩ := exists_radius hc z
  obtain ⟨C, hC⟩ := (continuous_fderiv_of_testFn hX).bounded_above_of_compact_support (hc.fderiv ℝ)
  have hcont : Continuous (fun r : ℝ => fderiv ℝ X (z + r * uθ θ) (uθ θ)) :=
    ((continuous_fderiv_of_testFn hX).comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const))).clm_apply continuous_const
  have hint : IntegrableOn (fun r : ℝ => fderiv ℝ X (z + r * uθ θ) (uθ θ)) (Ioi 0) := by
    have hS : IntegrableOn (fun r : ℝ => fderiv ℝ X (z + r * uθ θ) (uθ θ)) (Ioc 0 R1) := by
      refine Measure.integrableOn_of_bounded (M := C) (by simp) hcont.aestronglyMeasurable
        (ae_of_all _ fun r => ?_)
      calc ‖fderiv ℝ X (z + r * uθ θ) (uθ θ)‖
          ≤ ‖fderiv ℝ X (z + r * uθ θ)‖ * ‖uθ θ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C := by rw [norm_uθ, mul_one]; exact hC _
    refine hS.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
    rintro r ⟨hr, hnot⟩
    have : R1 < r := by
      by_contra h
      exact hnot ⟨hr, not_lt.1 h⟩
    simp [(hR r θ this).2]
  have htend : Tendsto (fun r : ℝ => X (z + r * uθ θ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R1] with r hr
    exact (hR r θ hr).1.symm
  have := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun r : ℝ => X (z + r * uθ θ))
    (by fun_prop : Continuous fun r : ℝ => X (z + r * uθ θ)).continuousWithinAt
    (fun r _ => hasDerivAt_radial hX z θ r) hint htend
  rw [this]; simp

theorem integral_angular {r : ℝ} (hr : 0 < r) :
    ∫ θ in Ioo (-Real.pi) Real.pi, fderiv ℝ X (z + r * uθ θ) (vθ θ) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcont : Continuous (fun θ : ℝ => fderiv ℝ X (z + r * uθ θ) (vθ θ)) :=
    ((continuous_fderiv_of_testFn hX).comp (continuous_const.add
      (continuous_const.mul continuous_uθ))).clm_apply continuous_vθ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ : ℝ => (r : ℂ)⁻¹ * X (z + r * uθ θ))
    (fun θ _ => ?_) (hcont.intervalIntegrable _ _)]
  · simp [uθ_pi]
  · have := (hasDerivAt_angular hX z r θ).const_mul (r : ℂ)⁻¹
    convert this using 1
    field_simp

omit hX in
theorem polar_integrand_eq {r θ : ℝ} (hr : 0 < r) :
    r • (dbar X (z + r * uθ θ) * ((r : ℂ) * uθ θ)⁻¹)
      = (fderiv ℝ X (z + r * uθ θ) (uθ θ) + Complex.I * fderiv ℝ X (z + r * uθ θ) (vθ θ)) / 2 := by
  set D := fderiv ℝ X (z + r * uθ θ)
  have hu : uθ θ = (Real.cos θ) • (1 : ℂ) + (Real.sin θ) • Complex.I := by
    simp [uθ, Complex.real_smul]
  have hv : vθ θ = (-Real.sin θ) • (1 : ℂ) + (Real.cos θ) • Complex.I := by
    simp [vθ, Complex.real_smul]
  have hDu : D (uθ θ) = Real.cos θ * D 1 + Real.sin θ * D Complex.I := by
    rw [hu, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hDv : D (vθ θ) = -Real.sin θ * D 1 + Real.cos θ * D Complex.I := by
    rw [hv, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have huinv : (uθ θ)⁻¹ = (Real.cos θ : ℂ) - Real.sin θ * Complex.I := by
    refine inv_eq_of_mul_eq_one_right ?_
    unfold uθ
    linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [hDu, hDv, Complex.real_smul, mul_inv, huinv]
  unfold dbar
  linear_combination ((D 1 + Complex.I * D Complex.I) / 2 *
      ((Real.cos θ : ℂ) - Real.sin θ * Complex.I)) * mul_inv_cancel₀ hr'
    + (-(D Complex.I) * Real.sin θ / 2) * Complex.I_sq

include hc in
/-- **C1a, one point.** `∫ (∂X/∂s̄)(s) (s − z)⁻¹ dA(s) = −π X(z)` for `X ∈ C_c^∞(ℂ)`. -/
theorem integral_dbar_mul_inv_sub' :
    ∫ s, dbar X s * (s - z)⁻¹ = -(Real.pi : ℂ) * X z := by
  have hT : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hA := integrableOn_target hX hc z continuous_uθ (fun θ => (norm_uθ θ).le)
  have hB := integrableOn_target hX hc z continuous_vθ (fun θ => (norm_vθ θ).le)
  rw [← integral_add_left_eq_self (fun s => dbar X s * (s - z)⁻¹) z]
  simp only [add_sub_cancel_left]
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  rw [setIntegral_congr_fun hT (g := fun q : ℝ × ℝ =>
      (fderiv ℝ X (z + q.1 * uθ q.2) (uθ q.2) + Complex.I * fderiv ℝ X (z + q.1 * uθ q.2) (vθ q.2)) / 2)
    (fun q hq => by
      simp only [Complex.polarCoord_symm_apply]
      exact polar_integrand_eq z hq.1)]
  rw [integral_div, integral_add hA (hB.const_mul Complex.I), integral_const_mul]
  have hAv : ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, fderiv ℝ X (z + q.1 * uθ q.2) (uθ q.2)
      = -(2 * Real.pi : ℂ) * X z := by
    have hA' : Integrable (fun q : ℝ × ℝ => fderiv ℝ X (z + q.1 * uθ q.2) (uθ q.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]; exact hA
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_symm _ hA']
    simp_rw [integral_radial hX hc z]
    rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [Real.pi_pos]),
      Complex.real_smul]
    push_cast; ring
  have hBv : ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, fderiv ℝ X (z + q.1 * uθ q.2) (vθ q.2)
      = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hB ⊢
    rw [setIntegral_prod _ hB]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℂ))
      (fun r hr => integral_angular hX z hr)]
    simp
  rw [hAv, hBv]; ring

end OnePoint

theorem integral_dbar_mul_inv_sub (X : ℂ → ℂ) (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hc : HasCompactSupport X) (z : ℂ) :
    ∫ s, dbar X s * (s - z)⁻¹ = -(Real.pi : ℂ) * X z :=
  integral_dbar_mul_inv_sub' hX hc z

/-! ## 4. C1a for `Φ_real` -/

theorem integrable_dbar_prod {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (X : ℂ → ℂ)
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hc : HasCompactSupport X) :
    Integrable (fun p : ℂ × (Fin n → ℝ) =>
        (p.1 - MvPolynomial.eval (fun i => (p.2 i : ℂ)) f)⁻¹ * dbar X p.1)
      (volume.prod (volume.restrict (Icc (0 : Fin n → ℝ) 1))) := by
  set K := tsupport (dbar X)
  have hK : IsCompact K := hasCompactSupport_dbar hc
  obtain ⟨C, hC⟩ := (continuous_dbar hX).bounded_above_of_compact_support (hasCompactSupport_dbar hc)
  have h1 := integrable_inv_sub_prod f hK
  have h1' : IntegrableOn (fun p : ℂ × (Fin n → ℝ) =>
        (p.1 - MvPolynomial.eval (fun i => (p.2 i : ℂ)) f)⁻¹) (K ×ˢ univ)
      (volume.prod (volume.restrict (Icc (0 : Fin n → ℝ) 1))) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]; exact h1
  have h2 : IntegrableOn (fun p : ℂ × (Fin n → ℝ) =>
        (p.1 - MvPolynomial.eval (fun i => (p.2 i : ℂ)) f)⁻¹ * dbar X p.1) (K ×ˢ univ)
      (volume.prod (volume.restrict (Icc (0 : Fin n → ℝ) 1))) := by
    refine h1'.mul_bdd ((continuous_dbar hX).comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hC p.1)
  refine h2.integrable_of_forall_notMem_eq_zero fun p hp => ?_
  have : p.1 ∉ K := fun h => hp ⟨h, mem_univ _⟩
  simp [image_eq_zero_of_notMem_tsupport this]

theorem phiReal_mul_dbar_eq {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (X : ℂ → ℂ) (s : ℂ) :
    PhiReal f s * dbar X s = ∫ x in Icc (0 : Fin n → ℝ) 1,
      (s - MvPolynomial.eval (fun i => (x i : ℂ)) f)⁻¹ * dbar X s := by
  unfold PhiReal; rw [integral_mul_const]

theorem integrable_phiReal_mul_dbar {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (X : ℂ → ℂ)
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hc : HasCompactSupport X) :
    Integrable (fun s => PhiReal f s * dbar X s) := by
  have := (integrable_dbar_prod f X hX hc).integral_prod_left
  simpa only [phiReal_mul_dbar_eq] using this

theorem integral_phiReal_mul_dbar {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (X : ℂ → ℂ)
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hc : HasCompactSupport X) :
    ∫ s, PhiReal f s * dbar X s
      = -(Real.pi : ℂ) * ∫ x in Set.Icc (0 : Fin n → ℝ) 1,
          X (MvPolynomial.eval (fun i => (x i : ℂ)) f) := by
  simp_rw [phiReal_mul_dbar_eq]
  rw [integral_integral_swap (f := fun s (x : Fin n → ℝ) =>
    (s - MvPolynomial.eval (fun i => (x i : ℂ)) f)⁻¹ * dbar X s) (integrable_dbar_prod f X hX hc)]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← integral_dbar_mul_inv_sub X hX hc]
  simp_rw [mul_comm]

/-! ## 5. C1b: the far field -/

theorem phiReal_eq_inv_of_far {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (hmom : MomentsVanish f)
    {R : ℝ} (hR : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1,
      ‖MvPolynomial.eval (fun i => (x i : ℂ)) f‖ ≤ R) {s : ℂ} (hs : R < ‖s‖) :
    PhiReal f s = s⁻¹ := by
  set Q := Icc (0 : Fin n → ℝ) 1
  set e := fun x : Fin n → ℝ => MvPolynomial.eval (fun i => (x i : ℂ)) f
  have hQ1 : volume Q = 1 := volume_cube
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR 0 ⟨le_rfl, zero_le_one⟩)
  have hs0 : 0 < ‖s‖ := lt_of_le_of_lt hR0 hs
  have hsne : s ≠ 0 := norm_pos_iff.1 hs0
  set q := R / ‖s‖
  have hq0 : 0 ≤ q := div_nonneg hR0 hs0.le
  have hq1 : q < 1 := (div_lt_one hs0).2 hs
  let F : ℕ → (Fin n → ℝ) → ℂ := fun m x => e x ^ m / s ^ (m + 1)
  have hFc : ∀ m, Continuous (F m) := fun m => ((continuous_evC f).pow m).div_const _
  have hFb : ∀ m, ∀ x ∈ Q, ‖F m x‖ ≤ q ^ m / ‖s‖ := by
    intro m x hx
    simp only [F, norm_div, norm_pow]
    rw [div_pow, pow_succ, div_div]
    gcongr
    exact hR x hx
  have hFi : ∀ m, Integrable (F m) (volume.restrict Q) := fun m =>
    (hFc m).continuousOn.integrableOn_compact isCompact_Icc
  have hsum : Summable fun m => ∫ x, ‖F m x‖ ∂(volume.restrict Q) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).div_const ‖s‖)
    calc ∫ x, ‖F m x‖ ∂(volume.restrict Q) ≤ ∫ _x in Q, q ^ m / ‖s‖ :=
          setIntegral_mono_on (hFi m).norm (integrableOn_const (by simp [hQ1]))
            measurableSet_Icc (hFb m)
      _ = q ^ m / ‖s‖ := by simp [measureReal_def, hQ1]
  have key := integral_tsum_of_summable_integral_norm hFi hsum
  have hpt : ∀ x ∈ Q, ∑' m, F m x = (s - e x)⁻¹ := by
    intro x hx
    have hlt : ‖e x / s‖ < 1 := by
      rw [norm_div]; exact (div_lt_one hs0).2 (lt_of_le_of_lt (hR x hx) hs)
    have : ∀ m, F m x = s⁻¹ * (e x / s) ^ m := fun m => by
      simp only [F, div_pow]; ring
    simp_rw [this]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hlt]
    field_simp
  have hint : ∀ m, ∫ x, F m x ∂(volume.restrict Q) = if m = 0 then s⁻¹ else 0 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [F, measureReal_def, hQ1]
    · simp only [F, integral_div, Nat.pos_iff_ne_zero.1 hm, ite_false]
      rw [hmom m hm, zero_div]
  unfold PhiReal
  rw [show (∫ x in Q, (s - MvPolynomial.eval (fun i => (x i : ℂ)) f)⁻¹)
      = ∫ x in Q, ∑' m, F m x from
      setIntegral_congr_fun measurableSet_Icc (fun x hx => (hpt x hx).symm)]
  rw [← key]
  simp_rw [hint]
  rw [tsum_ite_eq]

end Problem26

end
