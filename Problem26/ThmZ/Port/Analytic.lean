module

public import Problem26.ThmZ.Port.Series
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals `∫ exp(w L(x)) F(x) dμ(x)`: holomorphy and the power series at `0`

For a measure space `(X, μ)`, a measurable `L : X → ℝ` and `F : X → ℂ`, put
`expInt μ L F w = ∫ exp(w L(x)) F(x) dμ(x)`. In `ThmZ/Tame.lean` this is applied with
`L = log(y^a u)` and `F = y^b v` on the cube.

* `expInt_differentiableOn`: if `exp(s L)|F|` is integrable for every `s > s₀`, then `expInt` is
  holomorphic on `Re w > s₀`.
* `expInt_hasSumAt`: if `exp(±δ L)|F|` are integrable, then for `‖w‖ < δ`
  `expInt w = ∑_k w^k ∫ L^k/k! F dμ`, absolutely convergent. In particular
  `[w^k] expInt = (1/k!) ∫ L^k F dμ` (compare (7.7) in the paper).
-/

open MeasureTheory Filter Topology Complex
open scoped Nat

@[expose] public section
noncomputable section

namespace Problem26.ThmZ.Port

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {L : X → ℝ} {F : X → ℂ}

/-- `expInt μ L F w = ∫ exp(w L) F dμ`. -/
noncomputable def expInt (μ : Measure X) (L : X → ℝ) (F : X → ℂ) (w : ℂ) : ℂ :=
  ∫ x, cexp (w * L x) * F x ∂μ

lemma norm_cexp_mul_ofReal (w : ℂ) (y : ℝ) : ‖cexp (w * y)‖ = Real.exp (w.re * y) := by
  rw [Complex.norm_exp]; simp

/-- `exp(t |y|) ≤ exp(δ y) + exp(-δ y)` for `0 ≤ t ≤ δ`. -/
lemma exp_abs_le {t δ y : ℝ} (_ht : 0 ≤ t) (htδ : t ≤ δ) :
    Real.exp (t * |y|) ≤ Real.exp (δ * y) + Real.exp (-δ * y) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    have : Real.exp (t * y) ≤ Real.exp (δ * y) := Real.exp_le_exp.2 (by nlinarith)
    linarith [Real.exp_pos (-δ * y)]
  · rw [abs_of_nonpos hy]
    have : Real.exp (t * -y) ≤ Real.exp (-δ * y) := Real.exp_le_exp.2 (by nlinarith)
    linarith [Real.exp_pos (δ * y)]

lemma aesm_exp (hL : Measurable L) (hF : AEStronglyMeasurable F μ) (w : ℂ) :
    AEStronglyMeasurable (fun x => cexp (w * L x) * F x) μ := by
  refine AEStronglyMeasurable.mul ?_ hF
  exact (Complex.measurable_exp.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp hL))).aestronglyMeasurable

/-- **Power series at `0`.** -/
theorem expInt_hasSumAt (hL : Measurable L) (hF : AEStronglyMeasurable F μ) {δ : ℝ}
    (hplus : Integrable (fun x => Real.exp (δ * L x) * ‖F x‖) μ)
    (hminus : Integrable (fun x => Real.exp (-δ * L x) * ‖F x‖) μ)
    {w : ℂ} (hw : ‖w‖ < δ) :
    HasSumAt (PowerSeries.mk fun k => ∫ x, ((L x : ℂ) ^ k / k !) * F x ∂μ) w (expInt μ L F w) := by
  set B : X → ℝ := fun x => (Real.exp (δ * L x) + Real.exp (-δ * L x)) * ‖F x‖
  have hB : Integrable B μ := by
    refine (hplus.add hminus).congr (Eventually.of_forall fun x => ?_)
    simp only [B, Pi.add_apply]; ring
  set term : ℕ → X → ℂ := fun k x => ((w * L x) ^ k / k !) * F x
  have hmeasL : AEStronglyMeasurable (fun x => (L x : ℂ)) μ :=
    (Complex.measurable_ofReal.comp hL).aestronglyMeasurable
  have hterm_meas : ∀ k, AEStronglyMeasurable (term k) μ := fun k =>
    ((((Complex.measurable_ofReal.comp hL).const_mul w).pow_const k).div_const
      _).aestronglyMeasurable.mul hF
  have hnorm_term : ∀ k x, ‖term k x‖ = (‖w‖ * |L x|) ^ k / k ! * ‖F x‖ := by
    intro k x
    simp only [term, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      RCLike.norm_natCast, mul_pow]
  have hterm_le : ∀ k x, ‖term k x‖ ≤ B x := by
    intro k x
    rw [hnorm_term]
    have h1 : (‖w‖ * |L x|) ^ k / k ! ≤ Real.exp (‖w‖ * |L x|) := by
      have := Real.pow_div_factorial_le_exp (x := ‖w‖ * |L x|) (by positivity) k
      exact this
    have h2 := exp_abs_le (y := L x) (norm_nonneg w) hw.le
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
  have hterm_int : ∀ k, Integrable (term k) μ := fun k =>
    Integrable.mono' hB (hterm_meas k) (Eventually.of_forall (hterm_le k))
  have hsum_norm : Summable (fun k => ∫ x, ‖term k x‖ ∂μ) := by
    refine summable_of_sum_range_le (c := ∫ x, B x ∂μ) (fun k => integral_nonneg fun x =>
      norm_nonneg _) fun n => ?_
    rw [← integral_finsetSum _ fun k _ => (hterm_int k).norm]
    refine integral_mono (integrable_finsetSum _ fun k _ => (hterm_int k).norm) hB fun x => ?_
    simp only [hnorm_term]
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (Real.sum_le_exp_of_nonneg (by positivity) n).trans
      (exp_abs_le (y := L x) (norm_nonneg w) hw.le)
  have hHS := hasSum_integral_of_summable_integral_norm hterm_int hsum_norm
  have htsum : ∀ x, ∑' k, term k x = cexp (w * L x) * F x := by
    intro x
    have h := (NormedSpace.expSeries_div_hasSum_exp ((w * L x : ℂ))).mul_right (F x)
    rw [← Complex.exp_eq_exp_ℂ] at h
    exact h.tsum_eq
  simp_rw [htsum] at hHS
  have hcoef : ∀ k, (∫ x, term k x ∂μ) =
      (∫ x, ((L x : ℂ) ^ k / k !) * F x ∂μ) * w ^ k := by
    intro k
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [term, mul_pow]; ring
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum_norm
    rw [PowerSeries.coeff_mk, ← norm_pow, ← norm_mul, ← hcoef]
    exact norm_integral_le_integral_norm _
  · simpa [PowerSeries.coeff_mk, hcoef, expInt] using hHS

/-- **Holomorphy.** -/
theorem expInt_differentiableOn (hL : Measurable L) (hF : AEStronglyMeasurable F μ) {s₀ : ℝ}
    (hint : ∀ s : ℝ, s₀ < s → Integrable (fun x => Real.exp (s * L x) * ‖F x‖) μ) :
    DifferentiableOn ℂ (expInt μ L F) {w : ℂ | s₀ < w.re} := by
  intro w₀ hw₀
  simp only [Set.mem_ofPred_eq] at hw₀
  set σ := w₀.re
  set δ := (σ - s₀) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set B : X → ℝ := fun x =>
    (2 / δ) * ((Real.exp ((σ - δ) * L x) + Real.exp ((σ + δ) * L x)) * ‖F x‖)
  have hB : Integrable B μ := by
    have h1 := hint (σ - δ) (by rw [hδ]; linarith)
    have h2 := hint (σ + δ) (by rw [hδ]; linarith)
    simpa [B, add_mul] using (h1.add h2).const_mul (2 / δ)
  set F' : ℂ → X → ℂ := fun w x => cexp (w * L x) * (L x : ℂ) * F x
  have hbound : ∀ x, ∀ w ∈ Metric.ball w₀ (δ / 2), ‖F' w x‖ ≤ B x := by
    intro x w hw
    have hre : |w.re - σ| < δ / 2 := by
      have := Complex.abs_re_le_norm (w - w₀)
      rw [Metric.mem_ball, dist_eq_norm] at hw
      simp only [sub_re] at this
      linarith
    simp only [F', B, norm_mul, norm_cexp_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
    -- `|L| ≤ (2/δ) exp((δ/2)|L|)`
    have hLabs : |L x| ≤ (2 / δ) * Real.exp (δ / 2 * |L x|) := by
      have := Real.add_one_le_exp (δ / 2 * |L x|)
      rw [div_mul_eq_mul_div, le_div_iff₀ hδpos]
      nlinarith [abs_nonneg (L x)]
    have hexp : Real.exp (w.re * L x) * Real.exp (δ / 2 * |L x|) ≤
        Real.exp ((σ - δ) * L x) + Real.exp ((σ + δ) * L x) := by
      rw [← Real.exp_add]
      rcases le_total 0 (L x) with hl | hl
      · rw [abs_of_nonneg hl]
        have : Real.exp (w.re * L x + δ / 2 * L x) ≤ Real.exp ((σ + δ) * L x) :=
          Real.exp_le_exp.2 (by nlinarith [abs_lt.1 hre])
        linarith [Real.exp_pos ((σ - δ) * L x)]
      · rw [abs_of_nonpos hl]
        have : Real.exp (w.re * L x + δ / 2 * -L x) ≤ Real.exp ((σ - δ) * L x) :=
          Real.exp_le_exp.2 (by nlinarith [abs_lt.1 hre])
        linarith [Real.exp_pos ((σ + δ) * L x)]
    calc Real.exp (w.re * L x) * |L x| * ‖F x‖
        ≤ Real.exp (w.re * L x) * ((2 / δ) * Real.exp (δ / 2 * |L x|)) * ‖F x‖ := by
          gcongr
      _ = (2 / δ) * ((Real.exp (w.re * L x) * Real.exp (δ / 2 * |L x|)) * ‖F x‖) := by ring
      _ ≤ _ := by gcongr
  have hderiv : ∀ x, ∀ w ∈ Metric.ball w₀ (δ / 2),
      HasDerivAt (fun w => cexp (w * L x) * F x) (F' w x) w := by
    intro x w _
    have := ((hasDerivAt_id w).mul_const (L x : ℂ)).cexp.mul_const (F x)
    simpa [F'] using this
  have hF0 : Integrable (fun x => cexp (w₀ * L x) * F x) μ := by
    refine Integrable.mono' (hint σ (by linarith)) (aesm_exp hL hF w₀)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_cexp_mul_ofReal]
  have hmeasL : AEStronglyMeasurable (fun x => (L x : ℂ)) μ :=
    (Complex.measurable_ofReal.comp hL).aestronglyMeasurable
  have hF'm : AEStronglyMeasurable (F' w₀) μ := by
    have := (aesm_exp hL hF w₀).mul hmeasL
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [F', Pi.mul_apply]; ring
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (Metric.ball_mem_nhds w₀ (by positivity : 0 < δ / 2))
    (Eventually.of_forall fun w => aesm_exp hL hF w) hF0 hF'm
    (Eventually.of_forall hbound) hB (Eventually.of_forall hderiv)
  exact this.2.differentiableAt.differentiableWithinAt

/-- The coefficient integrands `L^k/k! · F` are integrable. -/
lemma integrable_pow_mul (hL : Measurable L) (hF : AEStronglyMeasurable F μ) {δ : ℝ} (hδ : 0 < δ)
    (hplus : Integrable (fun x => Real.exp (δ * L x) * ‖F x‖) μ)
    (hminus : Integrable (fun x => Real.exp (-δ * L x) * ‖F x‖) μ) (k : ℕ) :
    Integrable (fun x => ((L x : ℂ) ^ k / k !) * F x) μ := by
  set B : X → ℝ := fun x => (δ ^ k)⁻¹ * ((Real.exp (δ * L x) + Real.exp (-δ * L x)) * ‖F x‖)
  have hB : Integrable B μ := by
    refine ((hplus.add hminus).const_mul (δ ^ k)⁻¹).congr (Eventually.of_forall fun x => ?_)
    simp only [B, Pi.add_apply]; ring
  refine Integrable.mono' hB ?_ (Eventually.of_forall fun x => ?_)
  · exact (((Complex.measurable_ofReal.comp hL).pow_const k).div_const
      _).aestronglyMeasurable.mul hF
  · simp only [B, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      RCLike.norm_natCast]
    have h1 : (δ * |L x|) ^ k / k ! ≤ Real.exp (δ * |L x|) :=
      Real.pow_div_factorial_le_exp (x := δ * |L x|) (by positivity) k
    have h2 := exp_abs_le (y := L x) hδ.le le_rfl
    have h3 : |L x| ^ k / k ! = (δ ^ k)⁻¹ * ((δ * |L x|) ^ k / k !) := by
      rw [mul_pow]; field_simp
    rw [h3, mul_assoc]
    gcongr
    exact h1.trans h2

end Problem26.ThmZ.Port
