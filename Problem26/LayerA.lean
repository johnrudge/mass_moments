module

public import Problem26.SectorClaims
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Order.CompletePartialOrder

/-!
# Layer A: `LemmaA n → SectorRep n → ZGen → ThimbleMellin n`

This is Section 6 of the paper, with a different weight: here `k_w(s) = |s|^w s / s̄²` (`kw`), in
the paper `|s|^{w-1}`. The two have the same modulus. `mellinIntegrand f w = k_w · Φ_real`. The
steps are labelled A2–A5.

* A2 `integral_kw_inv`: `∫_{S_0} k_w(s) s⁻¹ dA = a ρ^w / w` (polar coordinates), with integrability
  (compare the paper, Lemma 6.1).
* A3 `integrableOn_mellinIntegrand` (all `w > 0`, from `LemmaA`) and `analyticOnNhd_Z`:
  `w ↦ B(w)` is real-analytic on `(0,∞)` (complex differentiation under the integral;
  compare the paper, Lemma 6.2).
* A4 `weighted_identity`: from test functions to the weight `k_w`, for `w ≥ w₀` (compare the paper,
  Lemma 6.4).
* A5 `thimbleMellin_of_sectorRep` (compare the paper, Proposition 6.6).
-/

open MeasureTheory MvPolynomial Filter Topology Set
open OAI.NumberTheory.Transcendence
open scoped ComplexConjugate

@[expose] public section
noncomputable section

namespace Problem26.LayerA

/-! ## The sector -/

theorem zero_not_mem_sector (ρ θ₁ θ₂ : ℝ) : (0 : ℂ) ∉ sector ρ θ₁ θ₂ := by
  intro h; simp [sector] at h

theorem ne_zero_of_mem_sector {ρ θ₁ θ₂ : ℝ} {s : ℂ} (hs : s ∈ sector ρ θ₁ θ₂) : s ≠ 0 :=
  fun h => zero_not_mem_sector ρ θ₁ θ₂ (h ▸ hs)

theorem sector_subset_slitPlane {ρ θ₁ θ₂ : ℝ} (h₂ : θ₂ ≤ Real.pi) :
    sector ρ θ₁ θ₂ ⊆ Complex.slitPlane := by
  intro s hs
  rw [Complex.mem_slitPlane_iff_arg]
  exact ⟨(hs.2.2.2.trans_le h₂).ne, norm_pos_iff.1 hs.1⟩

theorem isOpen_sector {ρ θ₁ θ₂ : ℝ} (h₂ : θ₂ ≤ Real.pi) : IsOpen (sector ρ θ₁ θ₂) := by
  have hc : ContinuousOn (fun s : ℂ => (‖s‖, Complex.arg s)) Complex.slitPlane :=
    continuous_norm.continuousOn.prodMk
      (fun s hs => (Complex.continuousAt_arg hs).continuousWithinAt)
  have : sector ρ θ₁ θ₂ = Complex.slitPlane ∩ (fun s : ℂ => (‖s‖, Complex.arg s)) ⁻¹'
      (Ioo 0 ρ ×ˢ Ioo θ₁ θ₂) := by
    ext s
    refine ⟨fun hs => ⟨sector_subset_slitPlane h₂ hs, ?_⟩, fun hs => ?_⟩
    · exact ⟨⟨hs.1, hs.2.1⟩, ⟨hs.2.2.1, hs.2.2.2⟩⟩
    · exact ⟨hs.2.1.1, hs.2.1.2, hs.2.2.1, hs.2.2.2⟩
  rw [this]
  exact hc.isOpen_inter_preimage Complex.isOpen_slitPlane (isOpen_Ioo.prod isOpen_Ioo)

theorem measurableSet_sector {ρ θ₁ θ₂ : ℝ} : MeasurableSet (sector ρ θ₁ θ₂) := by
  have h1 : Measurable (fun s : ℂ => ‖s‖) := measurable_norm
  have h2 : Measurable Complex.arg := Complex.measurable_arg
  exact (measurableSet_lt measurable_const h1).inter ((measurableSet_lt h1 measurable_const).inter
    ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_const)))

theorem sector_subset_ball {ρ θ₁ θ₂ : ℝ} : sector ρ θ₁ θ₂ ⊆ Metric.ball 0 ρ := by
  intro s hs; simpa using hs.2.1

theorem isBounded_sector {ρ θ₁ θ₂ : ℝ} : Bornology.IsBounded (sector ρ θ₁ θ₂) :=
  Metric.isBounded_ball.subset sector_subset_ball

/-! ## The weight `k_w(s) = |s|^w s / s̄²` -/

/-- `k_w(s) = |s|^w · s / s̄²`. -/
def kw (w : ℝ) (s : ℂ) : ℂ := ((‖s‖ ^ w : ℝ) : ℂ) * (s / (starRingEnd ℂ s) ^ 2)

theorem mellinIntegrand_eq {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : ℝ) (s : ℂ) :
    mellinIntegrand f w s = kw w s * PhiReal f s := rfl

theorem measurable_kw (w : ℝ) : Measurable (kw w) := by
  unfold kw
  fun_prop

theorem norm_kw {w : ℝ} {s : ℂ} (hs : s ≠ 0) : ‖kw w s‖ = ‖s‖ ^ (w - 1) := by
  have h0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  simp only [kw, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow,
    Complex.norm_conj]
  rw [abs_of_nonneg (Real.rpow_nonneg h0.le _), Real.rpow_sub_one h0.ne']
  field_simp

theorem continuousAt_kw {w : ℝ} {s : ℂ} (hs : s ≠ 0) : ContinuousAt (kw w) s := by
  unfold kw
  have h1 : ContinuousAt (fun s : ℂ => ‖s‖ ^ w) s :=
    continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hs))
  have h2 : starRingEnd ℂ s ^ 2 ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hs)
  exact (Complex.continuous_ofReal.continuousAt.comp h1).mul
    (continuousAt_id.div (Complex.continuous_conj.continuousAt.pow 2) h2)

/-- `k_w(s) · s⁻¹` in polar form. -/
theorem kw_mul_inv_polar (w r θ : ℝ) (hr : 0 < r) :
    (r : ℂ) * (kw w (Complex.polarCoord.symm (r, θ)) * (Complex.polarCoord.symm (r, θ))⁻¹)
      = ((r ^ (w - 1) : ℝ) : ℂ) * Complex.exp (2 * θ * Complex.I) := by
  set e : ℂ := Complex.exp (θ * Complex.I) with he
  have hs : Complex.polarCoord.symm (r, θ) = (r : ℂ) * e := by
    rw [Complex.polarCoord_symm_apply, he, Complex.exp_mul_I]
    push_cast; ring
  have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hconj : starRingEnd ℂ e = e⁻¹ := by
    rw [he, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [Complex.conj_ofReal]
  have he2 : Complex.exp (2 * θ * Complex.I) = e ^ 2 := by
    rw [he, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [he2, kw, hnorm, hs, map_mul, Complex.conj_ofReal, hconj]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrw : ((r ^ w : ℝ) : ℂ) = ((r ^ (w - 1) : ℝ) : ℂ) * r := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add_one hr.ne']; ring_nf
  rw [hrw]
  field_simp

/-! ## A2: the weight integral -/

theorem integrableOn_kw_inv {ρ θ₁ θ₂ w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun s => kw w s * s⁻¹) (sector ρ θ₁ θ₂) := by
  refine IntegrableOn.mono_set ?_ sector_subset_ball
  refine integrableOn_ball_of_norm_le_rpow (E := ℂ) (F := ℂ) (μ := volume) (C := 1) (α := 2 - w) ?_ ?_ ?_ ?_
  · simp
  · simp; linarith
  · refine Eventually.of_forall fun s => ?_
    by_cases hs : s = 0
    · subst hs; simp only [inv_zero, mul_zero, norm_zero, one_mul]
      positivity
    · rw [norm_mul, norm_kw hs, norm_inv, one_mul, ← Real.rpow_neg_one,
        ← Real.rpow_add (norm_pos_iff.2 hs)]
      apply le_of_eq; congr 1; ring
  · exact ((measurable_kw w).mul measurable_inv).aestronglyMeasurable

theorem integral_kw_inv {ρ θ₁ θ₂ w : ℝ} (hρ : 0 < ρ) (h₁ : -Real.pi < θ₁) (h₁₂ : θ₁ < θ₂)
    (h₂ : θ₂ ≤ Real.pi) (hw : 0 < w) :
    ∫ s in sector ρ θ₁ θ₂, kw w s * s⁻¹ = sectorConst θ₁ θ₂ * ((ρ ^ w : ℝ) : ℂ) / (w : ℂ) := by
  rw [← integral_indicator (isOpen_sector h₂).measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  have hP : Ioo 0 ρ ×ˢ Ioo θ₁ θ₂ ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨⟨hr, -⟩, ⟨ht1, ht2⟩⟩
    exact ⟨hr, ⟨by linarith, by linarith⟩⟩
  have key : ∀ p ∈ polarCoord.target,
      p.1 • (sector ρ θ₁ θ₂).indicator (fun s => kw w s * s⁻¹) (Complex.polarCoord.symm p)
        = (Ioo 0 ρ ×ˢ Ioo θ₁ θ₂).indicator
            (fun p : ℝ × ℝ => ((p.1 ^ (w - 1) : ℝ) : ℂ) * Complex.exp (2 * p.2 * Complex.I)) p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ1, hθ2⟩
    have hr : 0 < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have harg : Complex.arg (Complex.polarCoord.symm (r, θ)) = θ := by
      rw [Complex.polarCoord_symm_apply]
      simp only
      rw [Complex.arg_real_mul _ hr]
      exact_mod_cast Complex.arg_cos_add_sin_mul_I ⟨hθ1, hθ2.le⟩
    have hiff : Complex.polarCoord.symm (r, θ) ∈ sector ρ θ₁ θ₂ ↔
        (r, θ) ∈ Ioo 0 ρ ×ˢ Ioo θ₁ θ₂ := by
      simp only [sector, mem_ofPred_eq, hnorm, harg, mem_prod, mem_Ioo]
      tauto
    by_cases hm : (r, θ) ∈ Ioo 0 ρ ×ˢ Ioo θ₁ θ₂
    · rw [indicator_of_mem (hiff.2 hm), indicator_of_mem hm, Complex.real_smul, kw_mul_inv_polar w r θ hr]
    · rw [indicator_of_notMem (fun h => hm (hiff.1 h)), indicator_of_notMem hm, smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet key,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_right.2 hP, Measure.volume_eq_prod]
  have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => ((x ^ (w - 1) : ℝ) : ℂ)) (fun θ : ℝ => Complex.exp (2 * θ * Complex.I))
    (Ioo 0 ρ) (Ioo θ₁ θ₂)
  beta_reduce at hprod
  rw [hprod]
  have hr : ∫ x in Ioo 0 ρ, ((x ^ (w - 1) : ℝ) : ℂ) = ((ρ ^ w : ℝ) : ℂ) / w := by
    rw [integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hρ.le, integral_rpow (Or.inl (by linarith))]
    rw [sub_add_cancel, Real.zero_rpow hw.ne', sub_zero]
    push_cast; ring
  have hθ : ∫ θ in Ioo θ₁ θ₂, Complex.exp (2 * θ * Complex.I) = sectorConst θ₁ θ₂ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h₁₂.le]
    have h2I : (2 * Complex.I) ≠ 0 := by simp
    have := integral_exp_mul_complex (a := θ₁) (b := θ₂) h2I
    rw [sectorConst]
    convert this using 2
    · ext θ; ring_nf
    · ring_nf
  rw [hr, hθ]
  ring

/-! ## A3: integrability for all `w > 0`, and analyticity of `B` -/

theorem mellinIntegrand_eq_rpow_mul {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : ℝ) {s : ℂ}
    (hs : s ≠ 0) :
    mellinIntegrand f w s = ((‖s‖ ^ (w - 1) : ℝ) : ℂ) * mellinIntegrand f 1 s := by
  have h0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  simp only [mellinIntegrand, Real.rpow_one]
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add_one h0.ne', sub_add_cancel]

theorem norm_mellinIntegrand {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : ℝ) {s : ℂ} (hs : s ≠ 0) :
    ‖mellinIntegrand f w s‖ = ‖s‖ ^ (w - 1) * ‖mellinIntegrand f 1 s‖ := by
  rw [mellinIntegrand_eq_rpow_mul f w hs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- A3(i): `mellinIntegrand f w` is integrable on the sector for every `w > 0`. -/
theorem integrableOn_mellinIntegrand {n : ℕ} (hA : LemmaA n) {f : MvPolynomial (Fin n) ℂ}
    (hf : f ≠ 0) {ρ θ₁ θ₂ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) :
    IntegrableOn (mellinIntegrand f w) (sector ρ θ₁ θ₂) := by
  obtain ⟨C, hC⟩ := hA f hf ρ θ₁ θ₂ hρ
  rcases le_or_gt w 1 with h | h
  · exact (hC w ⟨hw, h⟩).1
  have h1 := (hC 1 ⟨one_pos, le_rfl⟩).1
  refine (h1.bdd_mul (c := ρ ^ (w - 1)) (f := fun s => ((‖s‖ ^ (w - 1) : ℝ) : ℂ)) ?_ ?_).congr ?_
  · exact (Complex.measurable_ofReal.comp (measurable_norm.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' ?_).2 (Eventually.of_forall fun s hs => ?_)
    · exact measurableSet_sector
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hs.2.1.le (by linarith)
  · refine (ae_restrict_iff' measurableSet_sector).2 (Eventually.of_forall fun s hs => ?_)
    exact (mellinIntegrand_eq_rpow_mul f w (ne_zero_of_mem_sector hs)).symm

/-- The complex extension of `B`: `G(z) = ∫_{S_0} |s|^{z-1} M₁(s) dA`, `M₁ = mellinIntegrand f 1`. -/
def Gc {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (ρ θ₁ θ₂ : ℝ) (z : ℂ) : ℂ :=
  ∫ s in sector ρ θ₁ θ₂, Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)) * mellinIntegrand f 1 s

theorem cexp_log_norm {s : ℂ} (hs : s ≠ 0) (w : ℝ) :
    Complex.exp (((w : ℂ) - 1) * (Real.log ‖s‖ : ℂ)) = ((‖s‖ ^ (w - 1) : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 hs), Complex.ofReal_exp]
  congr 1; push_cast; ring

theorem norm_cexp_log_norm {s : ℂ} (hs : s ≠ 0) (z : ℂ) :
    ‖Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ))‖ = ‖s‖ ^ (z.re - 1) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hs)]
  congr 1
  simp [Complex.mul_re]
  ring

theorem mellinB_eq_Gc {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (ρ θ₁ θ₂ w : ℝ) :
    mellinB f ρ θ₁ θ₂ w = Gc f ρ θ₁ θ₂ w := by
  refine setIntegral_congr_fun measurableSet_sector fun s hs => ?_
  have hs0 := ne_zero_of_mem_sector hs
  rw [mellinIntegrand_eq_rpow_mul f w hs0, cexp_log_norm hs0]

/-- `|log r| r^{x-1} ≤ (4/σ)(r^{σ/4-1} + r^{7σ/4-1})` for `σ/2 < x < 3σ/2`. -/
theorem log_rpow_bound {r σ x : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hx1 : σ / 2 < x)
    (hx2 : x < 3 * σ / 2) :
    |Real.log r| * r ^ (x - 1) ≤ 4 / σ * (r ^ (σ / 4 - 1) + r ^ (7 * σ / 4 - 1)) := by
  have hδ : 0 < σ / 4 := by positivity
  have h4 : 1 / (σ / 4) = 4 / σ := by field_simp
  have hA : 0 ≤ r ^ (σ / 4 - 1) := Real.rpow_nonneg hr.le _
  have hB : 0 ≤ r ^ (7 * σ / 4 - 1) := Real.rpow_nonneg hr.le _
  rcases le_or_gt r 1 with h | h
  · have hl := Real.abs_log_mul_self_rpow_lt r (σ / 4) hr h hδ
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _), h4] at hl
    have hsplit : r ^ (x - 1) = r ^ (σ / 4) * r ^ (x - 1 - σ / 4) := by
      rw [← Real.rpow_add hr]; ring_nf
    have hmono : r ^ (x - 1 - σ / 4) ≤ r ^ (σ / 4 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hr h (by linarith)
    rw [hsplit, ← mul_assoc]
    calc |Real.log r| * r ^ (σ / 4) * r ^ (x - 1 - σ / 4)
        ≤ 4 / σ * r ^ (σ / 4 - 1) :=
          mul_le_mul hl.le hmono (Real.rpow_nonneg hr.le _) (by positivity)
      _ ≤ _ := by nlinarith [show (0:ℝ) < 4 / σ by positivity]
  · have hlog : |Real.log r| ≤ 4 / σ * r ^ (σ / 4) := by
      rw [abs_of_nonneg (Real.log_nonneg h.le)]
      have := Real.log_le_rpow_div hr.le hδ
      rw [div_eq_mul_inv] at this
      calc Real.log r ≤ r ^ (σ / 4) * (σ / 4)⁻¹ := this
        _ = 4 / σ * r ^ (σ / 4) := by field_simp
    have hmono : r ^ (σ / 4) * r ^ (x - 1) ≤ r ^ (7 * σ / 4 - 1) := by
      rw [← Real.rpow_add hr]
      exact Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
    calc |Real.log r| * r ^ (x - 1) ≤ 4 / σ * r ^ (σ / 4) * r ^ (x - 1) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hr.le _)
      _ = 4 / σ * (r ^ (σ / 4) * r ^ (x - 1)) := by ring
      _ ≤ 4 / σ * r ^ (7 * σ / 4 - 1) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ _ := by nlinarith [show (0:ℝ) < 4 / σ by positivity]

theorem differentiableAt_Gc {n : ℕ} (hA : LemmaA n) {f : MvPolynomial (Fin n) ℂ} (hf : f ≠ 0)
    {ρ θ₁ θ₂ : ℝ} (hρ : 0 < ρ) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    DifferentiableAt ℂ (Gc f ρ θ₁ θ₂) z₀ := by
  set σ := z₀.re with hσ
  set μ := volume.restrict (sector ρ θ₁ θ₂)
  have hint : ∀ c : ℝ, 0 < c → IntegrableOn (mellinIntegrand f c) (sector ρ θ₁ θ₂) :=
    fun c hc => integrableOn_mellinIntegrand hA hf hρ hc
  have hM1 : AEStronglyMeasurable (mellinIntegrand f 1) μ := (hint 1 one_pos).aestronglyMeasurable
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable
      (fun s => Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)) * mellinIntegrand f 1 s) μ := fun z =>
    (by fun_prop : Measurable fun s : ℂ => Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)))
      |>.aestronglyMeasurable.mul hM1
  have hmeas' : AEStronglyMeasurable (fun s => (Real.log ‖s‖ : ℂ) *
      Complex.exp ((z₀ - 1) * (Real.log ‖s‖ : ℂ)) * mellinIntegrand f 1 s) μ :=
    (by fun_prop : Measurable fun s : ℂ =>
        (Real.log ‖s‖ : ℂ) * Complex.exp ((z₀ - 1) * (Real.log ‖s‖ : ℂ)))
      |>.aestronglyMeasurable.mul hM1
  have hint0 : Integrable
      (fun s => Complex.exp ((z₀ - 1) * (Real.log ‖s‖ : ℂ)) * mellinIntegrand f 1 s) μ := by
    refine (hint σ hz₀).norm.mono' (hmeas z₀) ?_
    refine (ae_restrict_iff' measurableSet_sector).2 (Eventually.of_forall fun s hs => ?_)
    have hs0 := ne_zero_of_mem_sector hs
    rw [norm_mul, norm_cexp_log_norm hs0, norm_mellinIntegrand f σ hs0]
  have hbound_int : Integrable (fun s => 4 / σ * (‖mellinIntegrand f (σ / 4) s‖ +
      ‖mellinIntegrand f (7 * σ / 4) s‖)) μ :=
    ((hint _ (by positivity)).norm.add (hint _ (by positivity)).norm).const_mul _
  have hbound : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball z₀ (σ / 2),
      ‖(Real.log ‖s‖ : ℂ) * Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)) * mellinIntegrand f 1 s‖
        ≤ 4 / σ * (‖mellinIntegrand f (σ / 4) s‖ + ‖mellinIntegrand f (7 * σ / 4) s‖) := by
    refine (ae_restrict_iff' measurableSet_sector).2 (Eventually.of_forall fun s hs z hz => ?_)
    have hs0 := ne_zero_of_mem_sector hs
    have hr := norm_pos_iff.2 hs0
    have hre : |z.re - σ| < σ / 2 := by
      have := Complex.abs_re_le_norm (z - z₀)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      simp only [Complex.sub_re] at this
      linarith
    rw [abs_lt] at hre
    rw [norm_mul, norm_mul, norm_cexp_log_norm hs0, Complex.norm_real, Real.norm_eq_abs,
      norm_mellinIntegrand f (σ / 4) hs0, norm_mellinIntegrand f (7 * σ / 4) hs0]
    have key := log_rpow_bound hr hz₀ (x := z.re) (by linarith) (by linarith)
    have hM : 0 ≤ ‖mellinIntegrand f 1 s‖ := norm_nonneg _
    calc |Real.log ‖s‖| * ‖s‖ ^ (z.re - 1) * ‖mellinIntegrand f 1 s‖
        ≤ 4 / σ * (‖s‖ ^ (σ / 4 - 1) + ‖s‖ ^ (7 * σ / 4 - 1)) * ‖mellinIntegrand f 1 s‖ :=
          mul_le_mul_of_nonneg_right key hM
      _ = _ := by ring
  have hderiv : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball z₀ (σ / 2),
      HasDerivAt (fun z => Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)) * mellinIntegrand f 1 s)
        ((Real.log ‖s‖ : ℂ) * Complex.exp ((z - 1) * (Real.log ‖s‖ : ℂ)) *
          mellinIntegrand f 1 s) z := by
    refine Eventually.of_forall fun s z _ => ?_
    have := ((((hasDerivAt_id z).sub_const 1).mul_const
      (Real.log ‖s‖ : ℂ)).cexp).mul_const (mellinIntegrand f 1 s)
    simp only [id] at this
    convert this using 1
    simp only [id, one_mul]
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (Metric.ball_mem_nhds z₀ (by positivity : (0 : ℝ) < σ / 2))
    (Eventually.of_forall fun z => hmeas z) hint0 hmeas' hbound hbound_int hderiv
  exact key.2.differentiableAt

theorem analyticAt_Gc_real {n : ℕ} (hA : LemmaA n) {f : MvPolynomial (Fin n) ℂ} (hf : f ≠ 0)
    {ρ θ₁ θ₂ : ℝ} (hρ : 0 < ρ) {w : ℝ} (hw : 0 < w) :
    AnalyticAt ℝ (fun w : ℝ => Gc f ρ θ₁ θ₂ (w : ℂ)) w := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (Gc f ρ θ₁ θ₂) {z : ℂ | 0 < z.re} := fun z hz =>
    (differentiableAt_Gc hA hf hρ hz).differentiableWithinAt
  have ha : AnalyticAt ℂ (Gc f ρ θ₁ θ₂) (w : ℂ) := hd.analyticOnNhd hU (w : ℂ) (by simpa using hw)
  exact (ha.restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt w) rfl

theorem analyticAt_ofReal (w : ℝ) : AnalyticAt ℝ (fun w : ℝ => (w : ℂ)) w :=
  Complex.ofRealCLM.analyticAt w

theorem analyticAt_rpow_ofReal {ρ : ℝ} (hρ : 0 < ρ) (w : ℝ) :
    AnalyticAt ℝ (fun w : ℝ => ((ρ ^ w : ℝ) : ℂ)) w := by
  have e : (fun w : ℝ => ((ρ ^ w : ℝ) : ℂ)) =
      fun w : ℝ => Complex.exp ((Real.log ρ : ℂ) * (w : ℂ)) := by
    funext w
    rw [Real.rpow_def_of_pos hρ, Complex.ofReal_exp]; push_cast; ring_nf
  rw [e]
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp_of_eq
    (analyticAt_const.mul (analyticAt_ofReal w)) rfl

/-- A3(ii): the function `Z(w) = (B(w) − a ρ^w / w)/(ε π)` is real-analytic on `(0,∞)`. -/
theorem analyticOnNhd_Z {n : ℕ} (hA : LemmaA n) {f : MvPolynomial (Fin n) ℂ} (hf : f ≠ 0)
    {ρ θ₁ θ₂ : ℝ} (hρ : 0 < ρ) (c : ℂ) :
    AnalyticOnNhd ℝ (fun w : ℝ => (mellinB f ρ θ₁ θ₂ w -
      sectorConst θ₁ θ₂ * ((ρ ^ w : ℝ) : ℂ) / (w : ℂ)) / c) (Ioi 0) := by
  intro w hw
  have hw : (0 : ℝ) < w := hw
  have h := (analyticAt_Gc_real (θ₁ := θ₁) (θ₂ := θ₂) hA hf hρ hw).sub
    (((analyticAt_const (v := sectorConst θ₁ θ₂)).mul
    (analyticAt_rpow_ofReal hρ w)).div (analyticAt_ofReal w) (by exact_mod_cast hw.ne'))
  have h' := h.mul (analyticAt_const (v := c⁻¹))
  refine h'.congr (Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, mellinB_eq_Gc, div_eq_mul_inv]

/-! ## A4: from test functions to the weight -/

/-- Cut-offs `χ_j = clamp((j+1)·dist(s, S_0ᶜ) − 1)`, continuous, compactly supported in `S_0`,
increasing to `1` on `S_0`. -/
def cutoff (S : Set ℂ) (j : ℕ) (s : ℂ) : ℂ :=
  ((max 0 (min 1 (((j : ℝ) + 1) * Metric.infDist s Sᶜ - 1)) : ℝ) : ℂ)

theorem continuous_cutoff (S : Set ℂ) (j : ℕ) : Continuous (cutoff S j) := by
  unfold cutoff
  exact Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
    ((continuous_const.mul (Metric.continuous_infDist_pt _)).sub continuous_const)))

theorem norm_cutoff_le (S : Set ℂ) (j : ℕ) (s : ℂ) : ‖cutoff S j s‖ ≤ 1 := by
  unfold cutoff
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem tsupport_cutoff_subset (S : Set ℂ) (j : ℕ) :
    tsupport (cutoff S j) ⊆ {s | 1 / ((j : ℝ) + 1) ≤ Metric.infDist s Sᶜ} := by
  refine closure_minimal (fun s hs => ?_)
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  simp only [Function.mem_support, cutoff, ne_eq, Complex.ofReal_eq_zero] at hs
  simp only [mem_setOf_eq]
  by_contra h
  push_neg at h
  apply hs
  have : ((j : ℝ) + 1) * Metric.infDist s Sᶜ - 1 ≤ 0 := by
    rw [lt_div_iff₀ hj] at h; linarith
  exact max_eq_left (le_trans (min_le_right _ _) this)

theorem tsupport_cutoff_subset' (S : Set ℂ) (j : ℕ) : tsupport (cutoff S j) ⊆ S := by
  intro s hs
  have h := tsupport_cutoff_subset S j hs
  by_contra hsS
  simp only [mem_setOf_eq, Metric.infDist_zero_of_mem (show s ∈ Sᶜ from hsS)] at h
  have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  linarith

theorem tendsto_cutoff {S : Set ℂ} (hS : IsOpen S) (hne : Sᶜ.Nonempty) {s : ℂ} (hs : s ∈ S) :
    Tendsto (fun j => cutoff S j s) atTop (𝓝 1) := by
  have hd : 0 < Metric.infDist s Sᶜ :=
    (hS.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hs)
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge (2 / Metric.infDist s Sᶜ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j₀] with j hj
  have h2 : 2 ≤ ((j : ℝ) + 1) * Metric.infDist s Sᶜ := by
    have : 2 / Metric.infDist s Sᶜ ≤ (j : ℝ) + 1 := by
      have : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    rwa [div_le_iff₀ hd] at this
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one]

theorem continuous_cutoff_mul_kw {ρ θ₁ θ₂ : ℝ} (h₂ : θ₂ ≤ Real.pi) (j : ℕ) (w : ℝ) :
    Continuous (fun s => cutoff (sector ρ θ₁ θ₂) j s * kw w s) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s ∈ tsupport (cutoff (sector ρ θ₁ θ₂) j)
  · exact (continuous_cutoff _ j).continuousAt.mul
      (continuousAt_kw (ne_zero_of_mem_sector (tsupport_cutoff_subset' _ j hs)))
  · have h0 := (notMem_tsupport_iff_eventuallyEq).1 hs
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [h0] with t ht
    simp [ht]

/-- A4: for `w ≥ w₀`, `∫_{S_0} k_w (Φ_real − s⁻¹) dA = ε π ∫ k_w(F u) g(u) du`. -/
theorem weighted_identity {n : ℕ} (hA : LemmaA n) {f : MvPolynomial (Fin n) ℂ} (hf : f ≠ 0)
    {ρ θ₁ θ₂ : ℝ} (hρ : 0 < ρ) (h₂ : θ₂ ≤ Real.pi)
    {N : ℕ} {F g : (Fin N → ℝ) → ℂ} {ε : ℂ} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hF : Measurable F) (hg : Measurable g) (hsupp : ∀ u, g u ≠ 0 → F u ∈ sector ρ θ₁ θ₂)
    (hint : Integrable (fun u => ‖F u‖ ^ (w₀ - 1) * ‖g u‖))
    (hid : ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ sector ρ θ₁ θ₂ →
        ∫ s in sector ρ θ₁ θ₂, φ s * (PhiReal f s - s⁻¹) = ε * Real.pi * ∫ u, φ (F u) * g u)
    {w : ℝ} (hw : w₀ ≤ w) :
    ∫ s in sector ρ θ₁ θ₂, kw w s * (PhiReal f s - s⁻¹)
      = ε * Real.pi * ∫ u, kw w (F u) * g u := by
  set S := sector ρ θ₁ θ₂ with hSdef
  have hw0 : 0 < w := lt_of_lt_of_le hw₀ hw
  have hSo : IsOpen S := isOpen_sector h₂
  have hne : Sᶜ.Nonempty := ⟨0, zero_not_mem_sector ρ θ₁ θ₂⟩
  -- left side
  have hL : IntegrableOn (fun s => kw w s * (PhiReal f s - s⁻¹)) S := by
    refine ((integrableOn_mellinIntegrand hA hf hρ hw0).sub (integrableOn_kw_inv hw0)).congr_fun
      (fun s _ => ?_) measurableSet_sector
    simp only [Pi.sub_apply, mellinIntegrand_eq]; ring
  have hlimL : Tendsto (fun j : ℕ => ∫ s in S, (cutoff S j s * kw w s) * (PhiReal f s - s⁻¹))
      atTop (𝓝 (∫ s in S, kw w s * (PhiReal f s - s⁻¹))) := by
    refine tendsto_integral_of_dominated_convergence (fun s => ‖kw w s * (PhiReal f s - s⁻¹)‖)
      (fun j => ?_) hL.norm (fun j => Eventually.of_forall fun s => ?_) ?_
    · have := ((continuous_cutoff S j).measurable.aestronglyMeasurable).mul hL.aestronglyMeasurable
      refine this.congr (Eventually.of_forall fun s => ?_)
      simp only [Pi.mul_apply]; ring
    · rw [mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff_le S j s)
    · refine (ae_restrict_iff' measurableSet_sector).2 (Eventually.of_forall fun s hs => ?_)
      have := (tendsto_cutoff hSo hne hs).mul_const (kw w s * (PhiReal f s - s⁻¹))
      simp only [one_mul] at this
      refine this.congr (fun j => ?_)
      ring
  -- right side
  have hbound_int : Integrable (fun u => ρ ^ (w - w₀) * (‖F u‖ ^ (w₀ - 1) * ‖g u‖)) :=
    hint.const_mul _
  have hpt : ∀ u, ‖kw w (F u) * g u‖ ≤ ρ ^ (w - w₀) * (‖F u‖ ^ (w₀ - 1) * ‖g u‖) := by
    intro u
    by_cases hgu : g u = 0
    · simp only [hgu, mul_zero, norm_zero]; rfl
    · have hFu := hsupp u hgu
      have hF0 := ne_zero_of_mem_sector hFu
      have hr := norm_pos_iff.2 hF0
      rw [norm_mul, norm_kw hF0]
      have e : ‖F u‖ ^ (w - 1) = ‖F u‖ ^ (w - w₀) * ‖F u‖ ^ (w₀ - 1) := by
        rw [← Real.rpow_add hr]; ring_nf
      rw [e, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (norm_nonneg _)
      exact Real.rpow_le_rpow hr.le hFu.2.1.le (by linarith)
  have hmeasR : ∀ j : ℕ, AEStronglyMeasurable
      (fun u => (cutoff S j (F u) * kw w (F u)) * g u) volume := fun j =>
    ((((continuous_cutoff S j).measurable.comp hF).mul ((measurable_kw w).comp hF)).mul
      hg).aestronglyMeasurable
  have hlimR : Tendsto (fun j : ℕ => ∫ u, (cutoff S j (F u) * kw w (F u)) * g u)
      atTop (𝓝 (∫ u, kw w (F u) * g u)) := by
    refine tendsto_integral_of_dominated_convergence _ hmeasR hbound_int
      (fun j => Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
    · rw [mul_assoc, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff_le S j _)).trans (hpt u)
    · by_cases hgu : g u = 0
      · simp only [hgu, mul_zero]; exact tendsto_const_nhds
      · have := (tendsto_cutoff hSo hne (hsupp u hgu)).mul_const (kw w (F u) * g u)
        simp only [one_mul] at this
        refine this.congr (fun j => ?_)
        ring
  have hseq : ∀ j : ℕ, ∫ s in S, (cutoff S j s * kw w s) * (PhiReal f s - s⁻¹)
      = ε * Real.pi * ∫ u, (cutoff S j (F u) * kw w (F u)) * g u := fun j =>
    hid _ (continuous_cutoff_mul_kw h₂ j w)
      (HasCompactSupport.mul_right (Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
        (isBounded_sector.subset (tsupport_cutoff_subset' S j))))
      ((tsupport_mul_subset_left).trans (tsupport_cutoff_subset' S j))
  exact tendsto_nhds_unique hlimL (((hlimR.const_mul (ε * Real.pi))).congr (fun j => (hseq j).symm))

/-! ## A5: `thimbleMellin_of_sectorRep` -/

/-- **Layer A** (step A5): `LemmaA n → SectorRep n → ZGen → ThimbleMellin n`. `ZGen` is applied with
`t = ‖F‖ · 1_{g ≠ 0}` (not the indicator of `F⁻¹(S_0)`, which is `SA ∅` only for algebraic `ρ`),
`g̃ = (F / F̄²) · g`, and `A = Z`. -/
theorem thimbleMellin_of_sectorRep {n : ℕ} (hA : LemmaA n) (hS : SectorRep n) (hZ : ZGen) :
    ThimbleMellin n := by
  intro f hq hnc hmom
  obtain ⟨ρ, θ₁, θ₂, ⟨hρ, h1, h12, h2, h12', hz1, hz2⟩, N, F, g, ε, w₀, hε, hw₀, hFSA, hgSA,
    hFm, hgm, hsupp, hint, hid⟩ := hS f hq hnc hmom
  have hf0 : f ≠ 0 := by simpa using hnc 0
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεπ : ε * (Real.pi : ℂ) ≠ 0 := mul_ne_zero hε0 hπ
  set Z : ℝ → ℂ := fun w => (mellinB f ρ θ₁ θ₂ w -
    sectorConst θ₁ θ₂ * ((ρ ^ w : ℝ) : ℂ) / (w : ℂ)) / (ε * Real.pi) with hZdef
  refine ⟨ρ, θ₁, θ₂, hρ, h1, h12, h2, h12', hz1, hz2, ε, Z, hε, fun w _ => ?_, fun L hL => ?_⟩
  · simp only [hZdef]
    field_simp
  classical
  set t : (Fin N → ℝ) → ℝ := fun u => if g u = 0 then 0 else ‖F u‖ with ht
  set g' : (Fin N → ℝ) → ℂ := fun u =>
    F u / (starRingEnd ℂ (F u) * starRingEnd ℂ (F u)) * g u with hg'
  have htSA : Geo.SA ∅ t := by
    simp only [ht]
    sadef
  have hg'SA : Geo.SA ∅ g' := by
    simp only [hg']
    sadef
  have hpt : ∀ w : ℝ, 0 < w → ∀ u, kw w (F u) * g u = ((t u ^ w : ℝ) : ℂ) * g' u := by
    intro w hw u
    by_cases hgu : g u = 0
    · simp [ht, hg', hgu]
    · simp only [ht, hg', hgu, if_false, kw]
      ring
  refine hZ N t g' ρ w₀ Z L htSA hg'SA (fun u => ?_) hw₀ ?_ (analyticOnNhd_Z hA hf0 hρ _)
    (fun w hw => ?_) hL
  · by_cases hgu : g u = 0
    · simp [ht, hgu, hρ.le]
    · simp only [ht, hgu, if_false]
      exact ⟨norm_nonneg _, (hsupp u hgu).2.1.le⟩
  · refine hint.congr (Eventually.of_forall fun u => ?_)
    by_cases hgu : g u = 0
    · simp [ht, hg', hgu]
    · have hF0 := ne_zero_of_mem_sector (hsupp u hgu)
      have hr := norm_pos_iff.2 hF0
      simp only [ht, hg', hgu, if_false, norm_mul, norm_div, Complex.norm_conj]
      rw [Real.rpow_sub_one hr.ne']
      field_simp
  · have hw0 : 0 < w := lt_of_lt_of_le hw₀ hw
    have e1 := weighted_identity hA hf0 hρ h2 hw₀ hFm hgm hsupp hint hid hw
    have e2 : ∫ s in sector ρ θ₁ θ₂, kw w s * (PhiReal f s - s⁻¹)
        = mellinB f ρ θ₁ θ₂ w - sectorConst θ₁ θ₂ * ((ρ ^ w : ℝ) : ℂ) / (w : ℂ) := by
      rw [← integral_kw_inv hρ h1 h12 h2 hw0, mellinB, ← integral_sub
        (integrableOn_mellinIntegrand hA hf0 hρ hw0) (integrableOn_kw_inv hw0)]
      refine setIntegral_congr_fun measurableSet_sector fun s _ => ?_
      simp only [mellinIntegrand_eq]; ring
    simp only [hZdef]
    rw [← e2, e1, mul_div_cancel_left₀ _ hεπ]
    exact integral_congr_ae (Eventually.of_forall (hpt w hw0))

end Problem26.LayerA
