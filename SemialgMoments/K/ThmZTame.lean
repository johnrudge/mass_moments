module

public import Problem26.ThmZ.Tame
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZLogStmt
public import SemialgMoments.K.ThmZMeas

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.Tame`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo Polynomial Asymptotics
open_orig OAI.NumberTheory.Transcendence.Rect
open scoped Nat

variable {N : ℕ}

/-- Period jets from a convergent power series with period coefficients. -/
lemma periodJets_of_hasSum {F : ℝ → ℂ} {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ w : ℝ, 0 < w → w < r → HasSum (fun k => c k * (w:ℂ) ^ k) (F w))
    (hs : Summable (fun k => ‖c k‖ * r ^ k))
    (hc : ∀ k, c k ∈ (periodRing KR)) : PeriodJets F := by
  intro K
  refine ⟨∑ k ∈ Finset.range K, Polynomial.C (c k) * X ^ k,
    PeriodPoly.sum _ fun k _ => (PeriodPoly.C (hc k)).mul (PeriodPoly.X.pow k), ?_⟩
  have hs' : Summable (fun j => ‖c (j + K)‖ * r ^ j) := by
    have := (summable_nat_add_iff K).mpr hs
    refine (this.mul_right (r ^ K)⁻¹).congr fun j => ?_
    have hrK : r ^ K ≠ 0 := pow_ne_zero _ hr.ne'
    rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hrK, mul_one]
  set S := ∑' j, ‖c (j + K)‖ * r ^ j
  refine IsBigO.of_bound S ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with w hw
  have h1 := (hasSum_nat_add_iff' K).mpr (hF w hw.1 hw.2)
  have h2 : HasSum (fun j => ‖c (j + K)‖ * r ^ j * w ^ K) (S * w ^ K) :=
    hs'.hasSum.mul_right _
  have heval : (∑ k ∈ Finset.range K, Polynomial.C (c k) * X ^ k).eval (w:ℂ) =
      ∑ k ∈ Finset.range K, c k * (w:ℂ) ^ k := by
    simp [eval_finsetSum]
  rw [heval, Real.norm_eq_abs (w ^ K), abs_of_pos (pow_pos hw.1 K)]
  refine h1.norm_le_of_bounded h2 fun j => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1, pow_add,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hw.1.le hw.2.le j) (norm_nonneg _)) (pow_nonneg hw.1.le K)

section Tame

variable {a b : Fin N → ℤ} {u v U V : BoxSpace N → ℝ}

end Tame

theorem tameClaim (hL : LogPeriodClaim) (N : ℕ) : TameClaim N := by
  intro a b u v w₀ ha hb hu hv hpos ⟨U, hUsa, hU⟩ ⟨V, hVsa, hV⟩ _hw₀
  have hUm := sa_measurable hUsa
  have hVm := sa_measurable hVsa
  have hLm : Measurable (tL a U) :=
    Real.measurable_log.comp ((sa_measurable (sa_laur a)).mul hUm)
  have hFm : Measurable (tF b V) :=
    Complex.measurable_ofReal.comp ((sa_measurable (sa_laur b)).mul hVm)
  -- the radius `δ`
  set A : ℝ := 1 + ∑ i, (a i : ℝ) with hA_def
  have hai : ∀ i, (0:ℝ) ≤ a i := fun i => by exact_mod_cast ha i
  have hA : ∀ i, (a i : ℝ) ≤ A := fun i => by
    have := Finset.single_le_sum (fun j _ => hai j) (Finset.mem_univ i)
    rw [hA_def]; linarith
  have hApos : 0 < A := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hai j)
    rw [hA_def]; linarith
  set δ : ℝ := (2 * A)⁻¹ with hδ_def
  have hδ : 0 < δ := by positivity
  have hδA : δ * A = 1 / 2 := by rw [hδ_def]; field_simp
  have hexp : ∀ s : ℝ, -δ < s → ∀ i, -1 < s * a i + b i := by
    intro s hs i
    have hbi : (0:ℝ) ≤ b i := by exact_mod_cast hb i
    have h1 : δ * a i ≤ 1 / 2 := hδA ▸ mul_le_mul_of_nonneg_left (hA i) hδ.le
    nlinarith [mul_nonneg (le_of_lt (by linarith : 0 < s + δ)) (hai i)]
  set μ : Measure (BoxSpace N) := volume.restrict box with hμ
  have hint : ∀ s : ℝ, -δ < s →
      Integrable (fun y => Real.exp (s * tL a U y) * ‖tF b V y‖) μ :=
    fun s hs => tame_integrable hu hv hpos hUm hVm hU hV (hexp s hs)
  set F : ℝ → ℂ := fun w => Port.expInt μ (tL a U) (tF b V) (w:ℂ) with hF_def
  have hFeq : ∀ w : ℝ, F w = ((∫ y in box, mono (cexp a b w) y * Kf u v w y : ℝ) : ℂ) := by
    intro w
    simp only [hF_def, Port.expInt, hμ]
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun open_box.measurableSet fun y hy => ?_
    rw [← tame_identity hU hV hpos hy w, tF]
    push_cast
    rfl
  refine ⟨1, F, one_ne_zero, ?_, ?_, fun w _ => by
    simp only [Polynomial.map_one, eval_one, one_mul]; exact (hFeq w).symm⟩
  · -- analyticity on `(0,∞)`
    have hd := Port.expInt_differentiableOn (μ := μ) hLm hFm.aestronglyMeasurable
      (s₀ := -δ) hint
    intro w hw
    have hopen : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hw' : (w:ℂ) ∈ {z : ℂ | -δ < z.re} := by
      simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith [mem_Ioi.mp hw]
    have ha' : AnalyticAt ℂ (Port.expInt μ (tL a U) (tF b V)) (w:ℂ) :=
      hd.analyticAt (hopen.mem_nhds hw')
    exact (ha'.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt w)
  · -- period jets at `0`
    have hplus := hint (δ / 2) (by linarith)
    have hminus := hint (-(δ / 2)) (by linarith)
    set c : ℕ → ℂ := fun k => ∫ x, ((tL a U x : ℂ) ^ k / k !) * tF b V x ∂μ with hc_def
    have hHS : ∀ w : ℝ, |w| < δ / 2 → Port.HasSumAt (PowerSeries.mk c) (w:ℂ) (F w) := by
      intro w hw
      exact Port.expInt_hasSumAt hLm hFm.aestronglyMeasurable hplus hminus
        (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hw)
    have hc : ∀ k, c k ∈ (periodRing KR) := by
      intro k
      have hi := Port.integrable_pow_mul hLm hFm.aestronglyMeasurable (δ := δ / 2)
        (by positivity) hplus hminus k
      set r : BoxSpace N → ℝ := fun x => Real.log (laur a x * U x) ^ k * (laur b x * V x)
        with hr_def
      have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hpt : ∀ x, ((tL a U x : ℂ) ^ k / k !) * tF b V x =
          (((k ! : ℝ)⁻¹ * r x : ℝ) : ℂ) := by
        intro x; simp only [hr_def, tL, tF]; push_cast; ring
      have hi' : Integrable (fun x => (((k ! : ℝ)⁻¹ * r x : ℝ) : ℂ)) μ :=
        hi.congr (Eventually.of_forall hpt)
      have hri : IntegrableOn r box := by
        have h3 := hi'.re
        simp only [RCLike.re_to_complex, Complex.ofReal_re] at h3
        refine (h3.const_mul (k ! : ℝ)).congr (Eventually.of_forall fun x => ?_)
        simp only
        rw [mul_inv_cancel_left₀ hk]
      have hcr : c k = (((k ! : ℚ)⁻¹ : ℚ) : ℂ) * ((∫ x in box, r x : ℝ) : ℂ) := by
        calc c k = ∫ x, (((k ! : ℝ)⁻¹ * r x : ℝ) : ℂ) ∂μ :=
              integral_congr_ae (Eventually.of_forall hpt)
          _ = _ := by rw [integral_complex_ofReal, integral_const_mul]; push_cast; rfl
      rw [hcr]
      have hmpos : ∀ x ∈ (box : Set (BoxSpace N)), 0 < laur a x * U x := fun x hx =>
        mul_pos (laur_pos a hx) (by rw [← hU hx]; exact hpos x (box_sub_tile hx))
      have hla := sa_laur a
      have hlb := sa_laur b
      exact mul_mem (ratCast_mem _)
        (hL N k (fun x => laur a x * U x) (fun x => laur b x * V x) (by sadef) (by sadef)
          hmpos hri)
    refine periodJets_of_hasSum (r := δ / 4) (by positivity) (fun w hw0 hw1 => ?_) ?_ hc
    · have h := (hHS w (by rw [abs_of_pos hw0]; linarith)).2
      simpa [PowerSeries.coeff_mk] using h
    · have h := (hHS (δ / 4) (by rw [abs_of_pos (by positivity)]; linarith)).1
      simpa [PowerSeries.coeff_mk, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδ] using h

end SemialgMoments.K.ThmZ
