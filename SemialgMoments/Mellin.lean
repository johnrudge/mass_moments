module

public import SemialgMoments.Growth
public import Problem26.Route
public import Problem26.LemmaA

/-!
# Mellin transforms on a sector

For `S = sector 1 γ₁ γ₂` and the weight `kw w s = |s|^w s / s̄²`:
* `integral_kw_pow`: `∫_S k_w s^{-j-1} dA = angC j / (w - j)` for `w > j`;
* `analytic_mellin`: `w ↦ ∫_S k_w H dA` is real-analytic on `(0,∞)` if the integrals converge;
* `tendsto_mellin_bounded`: `w ∫_S k_w h → 0` for bounded `h`;
* `integrableOn_kw_Phi`, `tendsto_mellin_Phi`: `w ∫_S k_w Φ → angC 0 · ν({0})`.
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.LayerA Problem26.LemmaAProof

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- `∫_{γ₁}^{γ₂} e^{(2-j) i θ} dθ`. -/
def angC (γ₁ γ₂ : ℝ) (j : ℕ) : ℂ := ∫ θ in γ₁..γ₂, Complex.exp (((2 : ℂ) - j) * θ * Complex.I)

theorem angC_zero {γ₁ γ₂ : ℝ} : angC γ₁ γ₂ 0 = sectorConst γ₁ γ₂ := by
  have h2I : (2 * Complex.I) ≠ 0 := by simp
  have := integral_exp_mul_complex (a := γ₁) (b := γ₂) h2I
  rw [sectorConst, angC]
  convert this using 2
  · ext θ; congr 1; push_cast; ring
  · ring_nf

theorem kw_mul_pow_polar (w r θ : ℝ) (hr : 0 < r) (j : ℕ) :
    (r : ℂ) * (kw w (Complex.polarCoord.symm (r, θ)) * (Complex.polarCoord.symm (r, θ))⁻¹ ^ (j + 1))
      = ((r ^ (w - 1 - j) : ℝ) : ℂ) * Complex.exp (((2 : ℂ) - j) * θ * Complex.I) := by
  have h := kw_mul_inv_polar w r θ hr
  have hs : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    push_cast; ring
  rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_assoc (r : ℂ), h]
  rw [hs, mul_inv, ← Complex.exp_neg, mul_pow, ← Complex.exp_nat_mul]
  have h1 : ((r ^ (w - 1 - j) : ℝ) : ℂ) = ((r ^ (w - 1) : ℝ) : ℂ) * ((r : ℂ)⁻¹) ^ j := by
    rw [Real.rpow_sub hr, Real.rpow_natCast]; push_cast; rw [inv_pow]; rfl
  have h2 : Complex.exp (((2 : ℂ) - j) * θ * Complex.I) = Complex.exp (2 * θ * Complex.I) *
      Complex.exp (j * -(θ * Complex.I)) := by rw [← Complex.exp_add]; ring_nf
  rw [h1, h2]; ring

theorem integrableOn_kw_pow {γ₁ γ₂ w : ℝ} {j : ℕ} (hw : (j : ℝ) < w) :
    IntegrableOn (fun s => kw w s * s⁻¹ ^ (j + 1)) (sector 1 γ₁ γ₂) := by
  refine IntegrableOn.mono_set ?_ sector_subset_ball
  refine integrableOn_ball_of_norm_le_rpow (E := ℂ) (F := ℂ) (μ := volume) (C := 1)
    (α := 2 + j - w) ?_ ?_ ?_ ?_
  · simp
  · simp; linarith
  · refine Eventually.of_forall fun s => ?_
    by_cases hs : s = 0
    · subst hs; simp only [inv_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, mul_zero, norm_zero, one_mul]
      positivity
    · rw [norm_mul, norm_kw hs, norm_pow, norm_inv, one_mul, ← Real.rpow_neg_one,
        ← Real.rpow_mul_natCast (norm_nonneg _), ← Real.rpow_add (norm_pos_iff.2 hs)]
      apply le_of_eq; congr 1; push_cast; ring
  · exact ((measurable_kw w).mul (measurable_inv.pow_const _)).aestronglyMeasurable

theorem integral_kw_pow {γ₁ γ₂ w : ℝ} {j : ℕ} (h₁ : -Real.pi < γ₁) (h₁₂ : γ₁ < γ₂)
    (h₂ : γ₂ ≤ Real.pi) (hw : (j : ℝ) < w) :
    ∫ s in sector 1 γ₁ γ₂, kw w s * s⁻¹ ^ (j + 1) = angC γ₁ γ₂ j / ((w : ℂ) - j) := by
  rw [← integral_indicator (isOpen_sector h₂).measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  have hP : Ioo (0 : ℝ) 1 ×ˢ Ioo γ₁ γ₂ ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨⟨hr, -⟩, ⟨ht1, ht2⟩⟩
    exact ⟨hr, ⟨by linarith, by linarith⟩⟩
  have key : ∀ p ∈ polarCoord.target,
      p.1 • (sector 1 γ₁ γ₂).indicator (fun s => kw w s * s⁻¹ ^ (j + 1)) (Complex.polarCoord.symm p)
        = (Ioo (0 : ℝ) 1 ×ˢ Ioo γ₁ γ₂).indicator
            (fun p : ℝ × ℝ => ((p.1 ^ (w - 1 - j) : ℝ) : ℂ) *
              Complex.exp (((2 : ℂ) - j) * p.2 * Complex.I)) p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ1, hθ2⟩
    have hr : 0 < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have harg : Complex.arg (Complex.polarCoord.symm (r, θ)) = θ := by
      rw [Complex.polarCoord_symm_apply]
      simp only
      rw [Complex.arg_real_mul _ hr]
      exact_mod_cast Complex.arg_cos_add_sin_mul_I ⟨hθ1, hθ2.le⟩
    have hiff : Complex.polarCoord.symm (r, θ) ∈ sector 1 γ₁ γ₂ ↔
        (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo γ₁ γ₂ := by
      simp only [sector, mem_ofPred_eq, hnorm, harg, mem_prod, mem_Ioo]
      tauto
    by_cases hm : (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo γ₁ γ₂
    · rw [indicator_of_mem (hiff.2 hm), indicator_of_mem hm, Complex.real_smul,
        kw_mul_pow_polar w r θ hr]
    · rw [indicator_of_notMem (fun h => hm (hiff.1 h)), indicator_of_notMem hm, smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet key,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_right.2 hP, Measure.volume_eq_prod]
  have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => ((x ^ (w - 1 - j) : ℝ) : ℂ))
    (fun θ : ℝ => Complex.exp (((2 : ℂ) - j) * θ * Complex.I)) (Ioo 0 1) (Ioo γ₁ γ₂)
  beta_reduce at hprod
  rw [hprod]
  have hr : ∫ x in Ioo (0 : ℝ) 1, ((x ^ (w - 1 - j) : ℝ) : ℂ) = 1 / ((w : ℂ) - j) := by
    rw [integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
    rw [show w - 1 - j + 1 = w - j by ring, Real.zero_rpow (by linarith), Real.one_rpow]
    push_cast; ring
  have hθ : ∫ θ in Ioo γ₁ γ₂, Complex.exp (((2 : ℂ) - j) * θ * Complex.I) = angC γ₁ γ₂ j := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h₁₂.le]; rfl
  rw [hr, hθ]
  ring

/-! ## Analyticity -/

theorem kw_eq_rpow_mul (w : ℝ) {s : ℂ} (hs : s ≠ 0) :
    kw w s = ((‖s‖ ^ (w - 1) : ℝ) : ℂ) * kw 1 s := by
  have h0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  simp only [kw, Real.rpow_one]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add_one h0.ne', sub_add_cancel]

variable {H : ℂ → ℂ} {γ₁ γ₂ : ℝ}

theorem analytic_mellin
    (hint : ∀ w : ℝ, 0 < w → IntegrableOn (fun s => kw w s * H s) (sector 1 γ₁ γ₂)) :
    AnalyticOnNhd ℝ (fun w : ℝ => ∫ s in sector 1 γ₁ γ₂, kw w s * H s) (Ioi 0) := by
  set μ := volume.restrict (sector 1 γ₁ γ₂)
  set M := fun s => kw 1 s * H s with hM
  let Gc : ℂ → ℂ := fun z => ∫ s in sector 1 γ₁ γ₂, Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)) * M s
  have hM1 : AEStronglyMeasurable M μ := (hint 1 one_pos).aestronglyMeasurable
  have hMw : ∀ w : ℝ, ∀ s, s ≠ 0 → ‖kw w s * H s‖ = ‖s‖ ^ (w - 1) * ‖M s‖ := by
    intro w s hs
    rw [kw_eq_rpow_mul w hs, mul_assoc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hd : ∀ z₀ : ℂ, 0 < z₀.re → DifferentiableAt ℂ Gc z₀ := by
    intro z₀ hz₀
    set σ := z₀.re with hσ
    have hmeas : ∀ z : ℂ, AEStronglyMeasurable
        (fun s => Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)) * M s) μ := fun z =>
      (by fun_prop : Measurable fun s : ℂ => Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)))
        |>.aestronglyMeasurable.mul hM1
    have hmeas' : AEStronglyMeasurable (fun s => (Real.log ‖s‖ : ℂ) *
        Complex.exp ((z₀ - 1) * (Real.log ‖s‖ : ℂ)) * M s) μ :=
      (by fun_prop : Measurable fun s : ℂ =>
          (Real.log ‖s‖ : ℂ) * Complex.exp ((z₀ - 1) * (Real.log ‖s‖ : ℂ)))
        |>.aestronglyMeasurable.mul hM1
    have hint0 : Integrable
        (fun s => Complex.exp ((z₀ - 1) * (Real.log ‖s‖ : ℂ)) * M s) μ := by
      refine (Integrable.norm (hint σ hz₀)).mono' (hmeas z₀) ?_
      refine (ae_restrict_iff' measurableSet_sector).2 (Eventually.of_forall fun s hs => ?_)
      have hs0 := ne_zero_of_mem_sector hs
      rw [norm_mul, norm_cexp_log_norm hs0, hMw σ s hs0]
    have hbound_int : Integrable (fun s => 4 / σ * (‖kw (σ / 4) s * H s‖ +
        ‖kw (7 * σ / 4) s * H s‖)) μ :=
      ((Integrable.norm (hint _ (by positivity))).add
        (Integrable.norm (hint _ (by positivity)))).const_mul _
    have hbound : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball z₀ (σ / 2),
        ‖(Real.log ‖s‖ : ℂ) * Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)) * M s‖
          ≤ 4 / σ * (‖kw (σ / 4) s * H s‖ + ‖kw (7 * σ / 4) s * H s‖) := by
      refine (ae_restrict_iff' measurableSet_sector).2 (Eventually.of_forall fun s hs z hz => ?_)
      have hs0 := ne_zero_of_mem_sector hs
      have hr := norm_pos_iff.2 hs0
      have hre : |z.re - σ| < σ / 2 := by
        have := Complex.abs_re_le_norm (z - z₀)
        rw [Metric.mem_ball, dist_eq_norm] at hz
        simp only [Complex.sub_re] at this
        linarith
      rw [abs_lt] at hre
      rw [hMw (σ / 4) s hs0, hMw (7 * σ / 4) s hs0, norm_mul _ (M s), norm_mul,
        norm_cexp_log_norm hs0, Complex.norm_real, Real.norm_eq_abs]
      have key := log_rpow_bound hr hz₀ (x := z.re) (by linarith) (by linarith)
      calc |Real.log ‖s‖| * ‖s‖ ^ (z.re - 1) * ‖M s‖
          ≤ 4 / σ * (‖s‖ ^ (σ / 4 - 1) + ‖s‖ ^ (7 * σ / 4 - 1)) * ‖M s‖ :=
            mul_le_mul_of_nonneg_right key (norm_nonneg _)
        _ = _ := by ring
    have hderiv : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball z₀ (σ / 2),
        HasDerivAt (fun z => Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)) * M s)
          ((Real.log ‖s‖ : ℂ) * Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)) * M s) z := by
      refine Eventually.of_forall fun s z _ => ?_
      have := ((((hasDerivAt_id z).sub_const 1).mul_const (Real.log ‖s‖ : ℂ)).cexp).mul_const (M s)
      simp only [id] at this
      convert this using 1
      simp only [id, one_mul]
      ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (Metric.ball_mem_nhds z₀ (by positivity : (0 : ℝ) < σ / 2))
      (Eventually.of_forall fun z => hmeas z) hint0 hmeas' hbound hbound_int
        hderiv).2.differentiableAt
  intro w hw
  have hw : (0 : ℝ) < w := hw
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticAt ℂ Gc (w : ℂ) :=
    (show DifferentiableOn ℂ Gc {z : ℂ | 0 < z.re} from fun z hz =>
      (hd z hz).differentiableWithinAt).analyticOnNhd hU (w : ℂ) (by simpa using hw)
  have h1 : AnalyticAt ℝ (fun w : ℝ => Gc (w : ℂ)) w :=
    (ha.restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt w) rfl
  refine h1.congr (Eventually.of_forall fun v => ?_)
  refine setIntegral_congr_fun measurableSet_sector fun s hs => ?_
  have hs0 := ne_zero_of_mem_sector hs
  simp only [hM]
  rw [cexp_log_norm hs0, ← mul_assoc, ← kw_eq_rpow_mul v hs0]

/-! ## Bounded functions -/

theorem norm_kw_le_one {w : ℝ} (hw : 1 ≤ w) {s : ℂ} (hs : s ∈ sector 1 γ₁ γ₂) : ‖kw w s‖ ≤ 1 := by
  rw [norm_kw (ne_zero_of_mem_sector hs)]
  exact Real.rpow_le_one (norm_nonneg _) hs.2.1.le (by linarith)

/-- Radial integral on the unit ball: `∫_{|s|<1} |s|^{w-2} dA = 2π/w`, as an upper bound. -/
theorem lintegral_rpow_ball {w : ℝ} (hw : 0 < w) :
    ∫⁻ s in ball (0 : ℂ) 1, ENNReal.ofReal (‖s‖ ^ (w - 2)) ≤
      ENNReal.ofReal (2 * Real.pi / w) := by
  have h1 : ∀ s : ℂ, (ball (0 : ℂ) 1).indicator (fun s => ENNReal.ofReal (‖s‖ ^ (w - 2))) s =
      (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ (w - 2))) ‖s‖ := by
    intro s
    by_cases h : ‖s‖ < 1
    · rw [indicator_of_mem (mem_ball_zero_iff.2 h), indicator_of_mem (show ‖s‖ ∈ Iio 1 from h)]
    · rw [indicator_of_notMem (fun h' => h (mem_ball_zero_iff.1 h')),
        indicator_of_notMem (show ‖s‖ ∉ Iio 1 from h)]
  rw [← lintegral_indicator measurableSet_ball]
  simp_rw [h1]
  rw [lintegral_radial _ ((by fun_prop : Measurable fun r : ℝ =>
    ENNReal.ofReal (r ^ (w - 2))).indicator measurableSet_Iio)]
  have h2 : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r *
      (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ (w - 2))) r =
      ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (r ^ (w - 1)) := by
    have : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r *
        (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ (w - 2))) r =
        (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ (w - 1))) r := by
      intro r hr
      have hr : 0 < r := hr
      by_cases h : r < 1
      · rw [indicator_of_mem (show r ∈ Iio 1 from h), indicator_of_mem (show r ∈ Iio 1 from h),
          ← ENNReal.ofReal_mul hr.le]
        congr 1
        rw [show w - 1 = (w - 2) + 1 by ring, Real.rpow_add_one hr.ne']; ring
      · rw [indicator_of_notMem (show r ∉ Iio 1 from h), indicator_of_notMem
          (show r ∉ Iio 1 from h), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi this, setLIntegral_indicator measurableSet_Iio,
      inter_comm, Ioi_inter_Iio]
    exact setLIntegral_congr Ioo_ae_eq_Ioc
  rw [h2]
  have h3 : IntervalIntegrable (fun r : ℝ => r ^ (w - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h3)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr =>
      Real.rpow_nonneg hr.1.le _)),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show w - 1 + 1 = w by ring, Real.zero_rpow hw.ne', Real.one_rpow]; ring

theorem integrableOn_kw {w : ℝ} (hw : 0 < w) : IntegrableOn (fun s => kw w s) (sector 1 γ₁ γ₂) ∧
    ∫ s in sector 1 γ₁ γ₂, ‖kw w s‖ ≤ 2 * Real.pi := by
  have h1 : ∫⁻ s in sector 1 γ₁ γ₂, ‖kw w s‖ₑ ≤ ENNReal.ofReal (2 * Real.pi / (w + 1)) := by
    refine le_trans ?_ (lintegral_rpow_ball (w := w + 1) (by linarith))
    refine (setLIntegral_mono' measurableSet_sector fun s hs => ?_).trans
      (lintegral_mono_set sector_subset_ball)
    rw [← ofReal_norm, norm_kw (ne_zero_of_mem_sector hs)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by congr 1; ring))
  have h2 : IntegrableOn (fun s => kw w s) (sector 1 γ₁ γ₂) :=
    ⟨(measurable_kw w).aestronglyMeasurable, h1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h2, ?_⟩
  rw [integral_norm_eq_lintegral_enorm h2.1]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  exact div_le_self (by positivity) (by linarith)

theorem integrableOn_kw_bounded {h : ℂ → ℂ} {C w : ℝ} (hw : 0 < w)
    (hm : AEStronglyMeasurable h (volume.restrict (sector 1 γ₁ γ₂)))
    (hC : ∀ s ∈ sector 1 γ₁ γ₂, ‖h s‖ ≤ C) :
    IntegrableOn (fun s => kw w s * h s) (sector 1 γ₁ γ₂) :=
  Integrable.mul_bdd (c := C) (integrableOn_kw hw).1 hm
    ((ae_restrict_iff' measurableSet_sector).2 (ae_of_all _ hC))

theorem tendsto_mellin_bounded {h : ℂ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ sector 1 γ₁ γ₂, ‖h s‖ ≤ C) :
    Tendsto (fun w : ℝ => (w : ℂ) * ∫ s in sector 1 γ₁ γ₂, kw w s * h s) (𝓝[>] 0) (𝓝 0) := by
  have hb : ∀ᶠ w : ℝ in 𝓝[>] 0, ‖(w : ℂ) * ∫ s in sector 1 γ₁ γ₂, kw w s * h s‖ ≤
      w * (2 * Real.pi * C) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw : 0 < w := hw
    obtain ⟨h1, h2⟩ := integrableOn_kw (γ₁ := γ₁) (γ₂ := γ₂) hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le]
    gcongr
    calc _ ≤ ∫ s in sector 1 γ₁ γ₂, ‖kw w s‖ * C := by
          refine norm_integral_le_of_norm_le ((Integrable.norm h1).mul_const C)
            ((ae_restrict_iff' measurableSet_sector).2 (ae_of_all _ fun s hs => ?_))
          rw [norm_mul]; gcongr; exact hC s hs
      _ ≤ _ := by rw [integral_mul_const]; gcongr
  refine squeeze_zero_norm' hb ?_
  have : Tendsto (fun w : ℝ => w * (2 * Real.pi * C)) (𝓝 0) (𝓝 (0 * (2 * Real.pi * C))) :=
    tendsto_id.mul_const _
  rw [zero_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

/-! ## The Cauchy transform -/

/-- `∫_S |k_w(s)| |s - z|⁻¹ dA ≤ 6π/w` for `0 < w ≤ 1`, uniformly in `z`. -/
theorem lintegral_kw_kernel {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (z : ℂ) :
    ∫⁻ s in sector 1 γ₁ γ₂, ‖kw w s * (s - z)⁻¹‖ₑ ≤ ENNReal.ofReal (6 * Real.pi / w) := by
  have hpt : ∀ s ∈ sector 1 γ₁ γ₂, ‖kw w s * (s - z)⁻¹‖ₑ ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (‖s‖ ^ (w - 2)) +
        (ball z 1).indicator (fun s => ENNReal.ofReal (‖s - z‖ ^ (w - 2))) s := by
    intro s hs
    have hs0 := norm_pos_iff.2 (ne_zero_of_mem_sector hs)
    rw [← ofReal_norm, norm_mul, norm_kw (ne_zero_of_mem_sector hs), norm_inv]
    rcases le_or_gt (‖s‖ / 2) ‖s - z‖ with h | h
    · refine le_trans ?_ le_self_add
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖s‖ ^ (w - 1) * ‖s - z‖⁻¹ ≤ ‖s‖ ^ (w - 1) * (‖s‖ / 2)⁻¹ := by gcongr
        _ = 2 * (‖s‖ ^ (w - 1) * ‖s‖⁻¹) := by rw [inv_div]; ring
        _ = 2 * ‖s‖ ^ (w - 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hs0]; congr 2; ring
    · have hs1 : ‖s‖ < 1 := hs.2.1
      rcases eq_or_ne (s - z) 0 with h0 | h0
      · rw [h0, norm_zero, inv_zero, mul_zero, ENNReal.ofReal_zero]; exact zero_le
      have hsz := norm_pos_iff.2 h0
      refine le_trans ?_ le_add_self
      rw [indicator_of_mem (by rw [mem_ball, dist_eq_norm]; linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖s‖ ^ (w - 1) ≤ ‖s - z‖ ^ (w - 1) :=
        Real.rpow_le_rpow_of_nonpos hsz (by linarith) (by linarith)
      calc ‖s‖ ^ (w - 1) * ‖s - z‖⁻¹ ≤ ‖s - z‖ ^ (w - 1) * ‖s - z‖⁻¹ := by gcongr
        _ = ‖s - z‖ ^ (w - 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hsz]; congr 1; ring
  have hm : Measurable fun s : ℂ => ENNReal.ofReal 2 * ENNReal.ofReal (‖s‖ ^ (w - 2)) := by fun_prop
  calc _ ≤ ∫⁻ s in sector 1 γ₁ γ₂, (ENNReal.ofReal 2 * ENNReal.ofReal (‖s‖ ^ (w - 2)) +
        (ball z 1).indicator (fun s => ENNReal.ofReal (‖s - z‖ ^ (w - 2))) s) :=
        setLIntegral_mono' measurableSet_sector hpt
    _ = (∫⁻ s in sector 1 γ₁ γ₂, ENNReal.ofReal 2 * ENNReal.ofReal (‖s‖ ^ (w - 2))) +
        ∫⁻ s in sector 1 γ₁ γ₂, (ball z 1).indicator
          (fun s => ENNReal.ofReal (‖s - z‖ ^ (w - 2))) s := lintegral_add_left hm _
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * Real.pi / w) +
        ENNReal.ofReal (2 * Real.pi / w) := by
      gcongr
      · rw [lintegral_const_mul _ (by fun_prop)]
        gcongr
        exact (lintegral_mono_set sector_subset_ball).trans (lintegral_rpow_ball hw)
      · refine (setLIntegral_le_lintegral _ _).trans ?_
        have h1 : ∀ s : ℂ, (ball z 1).indicator (fun s => ENNReal.ofReal (‖s - z‖ ^ (w - 2))) s =
            (ball (0 : ℂ) 1).indicator (fun s => ENNReal.ofReal (‖s‖ ^ (w - 2))) (s - z) := by
          intro s
          simp only [indicator, mem_ball, dist_eq_norm, sub_zero]
        simp_rw [h1]
        rw [lintegral_sub_right_eq_self (fun s => (ball (0 : ℂ) 1).indicator
          (fun s => ENNReal.ofReal (‖s‖ ^ (w - 2))) s), lintegral_indicator measurableSet_ball]
        exact lintegral_rpow_ball hw
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {f g : α → ℂ} {R : ℝ}

theorem integrable_kw_kernel (hf : Measurable f) (hg : Integrable g μ) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) :
    Integrable (fun p : ℂ × α => kw w p.1 * (p.1 - f p.2)⁻¹ * g p.2)
      ((volume.restrict (sector 1 γ₁ γ₂)).prod μ) := by
  have hm : AEStronglyMeasurable (fun p : ℂ × α => kw w p.1 * (p.1 - f p.2)⁻¹ * g p.2)
      ((volume.restrict (sector 1 γ₁ γ₂)).prod μ) :=
    (((measurable_kw w).comp measurable_fst).mul
      (measurable_fst.sub (hf.comp measurable_snd)).inv).aestronglyMeasurable.mul hg.1.comp_snd
  have hi : ∀ z, IntegrableOn (fun s => kw w s * (s - z)⁻¹) (sector 1 γ₁ γ₂) := fun z =>
    ⟨((measurable_kw w).mul (measurable_id.sub_const z).inv).aestronglyMeasurable,
      (lintegral_kw_kernel hw hw1 z).trans_lt ENNReal.ofReal_lt_top⟩
  rw [integrable_prod_iff' hm]
  refine ⟨ae_of_all _ fun x => Integrable.mul_const (hi (f x)) (g x), ?_⟩
  refine Integrable.mono' (hg.norm.const_mul (6 * Real.pi / w)) ?_ (ae_of_all _ fun x => ?_)
  · exact hm.norm.prod_swap.integral_prod_right'
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul _ (g x)]
    rw [integral_mul_const]
    gcongr
    rw [integral_norm_eq_lintegral_enorm (hi (f x)).1]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_kw_kernel hw hw1 (f x))

theorem integrableOn_kw_Phi (hf : Measurable f) (hg : Integrable g μ) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun s => kw w s * Phi μ f g s) (sector 1 γ₁ γ₂) := by
  have key : ∀ w : ℝ, 0 < w → w ≤ 1 →
      IntegrableOn (fun s => kw w s * Phi μ f g s) (sector 1 γ₁ γ₂) := by
    intro w hw hw1
    refine (integrable_kw_kernel (γ₁ := γ₁) (γ₂ := γ₂) hf hg hw hw1).integral_prod_left.congr
      (ae_of_all _ fun s => ?_)
    simp only [Phi, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  rcases le_or_gt w 1 with h | h
  · exact key w hw h
  · refine Integrable.mono (key 1 one_pos le_rfl)
      ((measurable_kw w).aestronglyMeasurable.mul (aesm_Phi hf hg).restrict)
      ((ae_restrict_iff' measurableSet_sector).2 (ae_of_all _ fun s hs => ?_))
    have hs0 := ne_zero_of_mem_sector hs
    rw [norm_mul, norm_mul, norm_kw hs0, norm_kw hs0]
    gcongr ?_ * _
    exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hs0) hs.2.1.le (by linarith)

/-- For `z ≠ 0` the kernel integral stays bounded as `w → 0`. -/
theorem kernel_bounded {z : ℂ} (hz : z ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 0 < w → w ≤ 1 →
    ‖∫ s in sector 1 γ₁ γ₂, kw w s * (s - z)⁻¹‖ ≤ C := by
  set T := ENNReal.ofReal (12 * Real.pi) + ENNReal.ofReal (4 * Real.pi) *
    ENNReal.ofReal |Real.log 1| + ENNReal.ofReal (4 * Real.pi) * Lg z with hT
  have hTt : T ≠ ⊤ := by
    simp only [hT, ne_eq, ENNReal.add_eq_top, ENNReal.ofReal_ne_top, not_or, false_or]
    exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lg_lt_top hz).ne⟩
  refine ⟨T.toReal, ENNReal.toReal_nonneg, fun w hw hw1 => ?_⟩
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hTt ?_)
  refine le_trans ?_ (K_bound 1 z)
  refine (setLIntegral_mono' measurableSet_sector fun s hs => ?_).trans
    (lintegral_mono_set sector_subset_ball)
  have hs0 := ne_zero_of_mem_sector hs
  rw [ofReal_norm, enorm_mul]
  gcongr ?_ * ?_
  · rw [← enorm_inv hs0, ← ofReal_norm, ← ofReal_norm, norm_kw hs0, norm_inv,
      ← Real.rpow_neg_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hs0)
      hs.2.1.le (by linarith))
  · rcases eq_or_ne (s - z) 0 with h | h
    · simp [h]
    · exact (enorm_inv h).le

theorem tendsto_mellin_Phi (hf : Measurable f) (hg : Integrable g μ) (h₁ : -Real.pi < γ₁)
    (h₁₂ : γ₁ < γ₂) (h₂ : γ₂ ≤ Real.pi) :
    Tendsto (fun w : ℝ => (w : ℂ) * ∫ s in sector 1 γ₁ γ₂, kw w s * Phi μ f g s) (𝓝[>] 0)
      (𝓝 (angC γ₁ γ₂ 0 * ∫ x in f ⁻¹' {0}, g x ∂μ)) := by
  have hfm : MeasurableSet (f ⁻¹' {0}) := hf (measurableSet_singleton 0)
  let J : ℝ → ℂ → ℂ := fun w z => ∫ s in sector 1 γ₁ γ₂, kw w s * (s - z)⁻¹
  have hev : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w ∧ w ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with w hw using hw
  have hfub : ∀ᶠ w : ℝ in 𝓝[>] 0, ∫ x, ((w : ℂ) * J w (f x)) * g x ∂μ =
      (w : ℂ) * ∫ s in sector 1 γ₁ γ₂, kw w s * Phi μ f g s := by
    filter_upwards [hev] with w hw
    have h1 := integrable_kw_kernel (γ₁ := γ₁) (γ₂ := γ₂) hf hg hw.1 hw.2
    have h2 : ∀ s, kw w s * Phi μ f g s = ∫ x, kw w s * (s - f x)⁻¹ * g x ∂μ := fun s => by
      simp only [Phi, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    simp_rw [h2]
    rw [integral_integral_swap h1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [J]
    rw [integral_mul_const]; ring
  have hlim : ∀ x, Tendsto (fun w : ℝ => ((w : ℂ) * J w (f x)) * g x) (𝓝[>] 0)
      (𝓝 ((f ⁻¹' {0}).indicator (fun x => angC γ₁ γ₂ 0 * g x) x)) := by
    intro x
    by_cases hx : f x = 0
    · rw [indicator_of_mem (show x ∈ f ⁻¹' {0} from hx)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with w hw
      have := integral_kw_pow (j := 0) h₁ h₁₂ h₂ (w := w) (by simpa using hw.1)
      simp only [zero_add, pow_one, CharP.cast_eq_zero, sub_zero] at this
      simp only [J, hx, sub_zero]
      rw [this]
      have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.1.ne'
      field_simp
    · rw [indicator_of_notMem (show x ∉ f ⁻¹' {0} from hx)]
      obtain ⟨C, hC0, hC⟩ := kernel_bounded (γ₁ := γ₁) (γ₂ := γ₂) hx
      have h1 : Tendsto (fun w : ℝ => (w : ℂ) * J w (f x)) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun w : ℝ => w * C) ?_ ?_
        · filter_upwards [hev] with w hw
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.1.le]
          gcongr
          · exact hw.1.le
          · exact hC w hw.1 hw.2
        · have : Tendsto (fun w : ℝ => w * C) (𝓝 0) (𝓝 (0 * C)) := tendsto_id.mul_const _
          rw [zero_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
      simpa using h1.mul_const (g x)
  have hdom : Tendsto (fun w : ℝ => ∫ x, ((w : ℂ) * J w (f x)) * g x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (f ⁻¹' {0}).indicator (fun x => angC γ₁ γ₂ 0 * g x) x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 6 * Real.pi * ‖g x‖) ?_ ?_
      (hg.norm.const_mul _) (ae_of_all _ hlim)
    · filter_upwards [hev] with w hw
      have hJm : StronglyMeasurable (J w) := by
        have : Measurable fun p : ℂ × ℂ => kw w p.2 * (p.2 - p.1)⁻¹ :=
          ((measurable_kw w).comp measurable_snd).mul (measurable_snd.sub measurable_fst).inv
        exact this.stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (sector 1 γ₁ γ₂))
      exact ((hJm.measurable.comp hf).const_mul _).aestronglyMeasurable.mul hg.1
    · filter_upwards [hev] with w hw
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.1.le]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : ‖J w (f x)‖ ≤ 6 * Real.pi / w := by
        refine (norm_integral_le_lintegral_norm _).trans
          (ENNReal.toReal_le_of_le_ofReal (by have := hw.1; positivity) ?_)
        simp_rw [ofReal_norm]
        exact lintegral_kw_kernel hw.1 hw.2 (f x)
      calc w * ‖J w (f x)‖ ≤ w * (6 * Real.pi / w) := by gcongr; exact hw.1.le
        _ = _ := by have := hw.1.ne'; field_simp
  rw [integral_indicator hfm, integral_const_mul] at hdom
  exact hdom.congr' hfub

end SemialgMoments

end
