module

public import SemialgMoments.Region
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Superexponentially small moments vanish (paper, Theorem 1.8, for a pair over `ℝ_alg`)
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

theorem dense_Qbar : Dense (KZ.Qbar : Set ℂ) := by
  have := Geo.SA.dense_const ∅ ℂ
  refine this.mono fun x hx => ?_
  exact mem_algebraicClosure_iff.mpr (Geo.SA.const_complex_empty_iff.mp hx)

theorem re_lt_norm_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z.re < ‖z‖ :=
  (le_abs_self _).trans_lt (Complex.abs_re_lt_norm.2 h)

theorem continuousAt_mob {c t : ℂ} (h : 1 - c * t ≠ 0) : ContinuousAt (mob c) t :=
  continuousAt_id.div (by fun_prop) h

/-- Bending by a small imaginary parameter moves every nonzero point off the positive ray. -/
theorem eventually_mob_off_ray {t : ℂ} (ht : t ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (mob (Complex.I * ε) t).re < ‖mob (Complex.I * ε) t‖ := by
  rcases (Complex.re_le_norm t).lt_or_eq with hlt | heq
  · have h1 : ContinuousAt (fun ε : ℝ => t / (1 - Complex.I * ε * t)) 0 := by
      refine continuousAt_const.div (by fun_prop) (by simp)
    have h2 : ∀ᶠ ε : ℝ in 𝓝 0, (t / (1 - Complex.I * ε * t)).re < ‖t / (1 - Complex.I * ε * t)‖ := by
      refine (Complex.continuous_re.continuousAt.comp h1).eventually_lt h1.norm ?_
      simpa using hlt
    exact h2.filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    have him : t.im = 0 := by
      by_contra h
      exact absurd heq (re_lt_norm_of_im_ne h).ne
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, t = x := ⟨t.re, by apply Complex.ext <;> simp [him]⟩
    have hx : x ≠ 0 := by rintro rfl; simp at ht
    apply re_lt_norm_of_im_ne
    have hns : 0 < Complex.normSq (1 - Complex.I * ε * x) := by
      rw [Complex.normSq_pos]
      intro h
      have := congrArg Complex.re h
      simp at this
    have : (mob (Complex.I * ε) x).im = ε * x ^ 2 / Complex.normSq (1 - Complex.I * ε * x) := by
      rw [mob, Complex.div_im]
      simp; ring
    rw [this]
    positivity

/-- Choice of the parameters of a (bent) cone with apex `0` around the direction `u`. -/
theorem choose_params {E : Set ℂ} (hE : E.Finite) {u : ℂ} (hu : ‖u‖ = 1) {R' : ℝ} (hR' : 0 ≤ R') :
    ∃ (c ω : ℂ) (k : ℕ), c ∈ KZ.Qbar ∧ ω ∈ KZ.Qbar ∧ ω ≠ 0 ∧ c ≠ 0 ∧ 2 ≤ k ∧
      ‖c‖ * (‖ω‖ * (R' + ‖(0 : ℂ)‖) + 1) ≤ 1 / 2 ∧
      (∀ t ∈ openCone (-ang k) (ang k), 1 + c * t ≠ 0) ∧
      (∀ s ∈ cReg 0 ω c (-ang k) (ang k), s ∉ E) ∧
      (∃ x : ℝ, 0 < x ∧ 3 / 4 < ‖c * x / (1 + c * x)‖) ∧
      Real.cos (ang (k + 1)) * ‖ω * u‖ < (ω * u).re := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  set v := u⁻¹ with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_inv, hu, inv_one]
  have hv0 : v ≠ 0 := inv_ne_zero hu0
  -- `ε`
  have e1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ e ∈ E, e ≠ 0 →
      (mob (Complex.I * ε) (v * e)).re < ‖mob (Complex.I * ε) (v * e)‖) ∧
      ε * (2 * R' + 1) < 1 / 2 := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all_finite hE]
      intro e _
      by_cases h : e = 0
      · simp [h]
      · simpa [h] using eventually_mob_off_ray (mul_ne_zero hv0 h)
    · have : ContinuousAt (fun ε : ℝ => ε * (2 * R' + 1)) 0 := by fun_prop
      exact (this.eventually_lt continuousAt_const (by simp)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 e1
  obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn (show (0 : ℝ) < δ from hδ)
  obtain ⟨hqE, hqR⟩ := hδs ⟨hq0, hqδ⟩
  set c : ℂ := Complex.I * (q : ℝ) with hc
  have hcn : ‖c‖ = q := by
    rw [hc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hcQ : c ∈ KZ.Qbar := by
    refine mul_mem (mem_algebraicClosure_iff.mpr ?_) ?_
    · exact .of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
    · simpa using KZ.Qbar.algebraMap_mem q
  have hc0 : c ≠ 0 := by rw [← norm_pos_iff, hcn]; exact hq0
  -- `k`
  have e2 : ∀ᶠ k : ℕ in atTop, (∀ e ∈ E, e ≠ 0 →
      (mob c (v * e)).re < Real.cos (ang k) * ‖mob c (v * e)‖) ∧ 2 ≤ k := by
    refine Filter.Eventually.and ?_ (eventually_ge_atTop 2)
    rw [Filter.eventually_all_finite hE]
    intro e he
    by_cases h : e = 0
    · simp [h]
    · have h1 := tendsto_cos_ang.mul_const ‖mob c (v * e)‖
      rw [one_mul] at h1
      simpa [h] using h1.eventually_const_lt (hqE e he h)
  obtain ⟨k, hkE, hk⟩ := e2.exists
  -- `ω`
  have e3 : ∀ᶠ ω : ℂ in 𝓝 v, (∀ e ∈ E, e ≠ 0 →
      (mob c (ω * e)).re < Real.cos (ang k) * ‖mob c (ω * e)‖) ∧
      (Real.cos (ang (k + 1)) * ‖ω * u‖ < (ω * u).re ∧ ‖ω‖ < 2 ∧ ω ≠ 0) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · rw [Filter.eventually_all_finite hE]
      intro e he
      by_cases h : e = 0
      · simp [h]
      · have h0 : 1 - c * (v * e) ≠ 0 := by
          intro h0
          have := hqE e he h
          rw [mob, h0] at this; simp at this
        have h1 : ContinuousAt (fun ω => mob c (ω * e)) v :=
          (continuousAt_mob h0).comp (f := fun ω => ω * e) (by fun_prop)
        simpa [h] using (Complex.continuous_re.continuousAt.comp h1).eventually_lt
          (continuousAt_const.mul h1.norm) (hkE e he h)
    · refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      rw [hv, inv_mul_cancel₀ hu0]
      simpa using cos_ang_lt_one (k + 1)
    · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by rw [hv1]; norm_num)
    · exact isOpen_ne.mem_nhds hv0
  obtain ⟨ω, hωQ, hω⟩ := dense_Qbar.inter_nhds_nonempty e3
  obtain ⟨hωE, hωu, hω2, hω0⟩ := hω
  have hk0 := ang_pos k
  have hkπ : ang k ≤ Real.pi := by linarith [ang_le hk, Real.pi_pos]
  refine ⟨c, ω, k, hcQ, hωQ, hω0, hc0, hk, ?_, ?_, ?_, ?_, hωu⟩
  · rw [hcn, norm_zero, add_zero]
    refine le_trans ?_ hqR.le
    gcongr
  · intro t ht h0
    rw [mem_openCone_symm hk0.le hkπ] at ht
    have h1 : 0 < t.re := lt_of_le_of_lt (mul_nonneg (cos_ang_pos hk).le (norm_nonneg _)) ht
    have h2 := congrArg Complex.im h0
    simp [hc] at h2
    rcases h2 with h2 | h2
    · exact hq0.ne' (by exact_mod_cast h2)
    · exact h1.ne' h2
  · intro s hs hsE
    have hs' : mob c (ω * (s - 0)) ∈ closedCone (-ang k) (ang k) := hs
    rw [mem_closedCone_symm hk0.le hkπ, sub_zero] at hs'
    have hs0 : s ≠ 0 := by rintro rfl; exact hs'.1 (by simp [mob])
    exact absurd hs'.2 (not_le.2 (hωE s hsE hs0))
  · refine ⟨10 / q, by positivity, ?_⟩
    have h1 : c * ((10 / q : ℝ) : ℂ) = 10 * Complex.I := by
      have : ((q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      rw [hc, Complex.ofReal_div, mul_div_assoc', div_eq_iff this]; push_cast; ring
    rw [h1, norm_div, lt_div_iff₀ (norm_pos_iff.2 (by
      intro h; have := congrArg Complex.re h; simp at this))]
    have h2 : ‖(10 * Complex.I : ℂ)‖ = 10 := by simp
    have h3 : ‖(1 + 10 * Complex.I : ℂ)‖ ≤ 11 := by
      refine (norm_add_le _ _).trans ?_
      rw [h2, norm_one]; norm_num
    rw [h2]; linarith

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-- The continued germ `Σ M_m s^{-m-1}`. -/
def Hhat (f g : (Fin N → ℝ) → ℂ) (s : ℂ) : ℂ := ∑' m : ℕ, mom f g m * (s⁻¹) ^ (m + 1)

/-- Superexponential decay of the moments. -/
def SmallMom (f g : (Fin N → ℝ) → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m, ‖mom f g m‖ ≤ C * ε ^ m

theorem Hhat_eq_Phi (h : Nice f g R) {s : ℂ} (hs : R < ‖s‖) : Hhat f g s = Phi volume f g s :=
  (hasSum_Phi h.meas_f h.bd h.int_g hs).tsum_eq

theorem differentiableOn_Hhat (hM : SmallMom f g) : DifferentiableOn ℂ (Hhat f g) {0}ᶜ := by
  intro s₀ hs₀
  have hs0 : 0 < ‖s₀‖ := norm_pos_iff.2 hs₀
  set r := ‖s₀‖ / 2
  have hr : 0 < r := by positivity
  obtain ⟨C, hC⟩ := hM (r / 2) (by positivity)
  have hopen : IsOpen {s : ℂ | r < ‖s‖} := isOpen_lt continuous_const continuous_norm
  have hsum : Summable fun m : ℕ => C * r⁻¹ * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have key : DifferentiableOn ℂ (Hhat f g) {s : ℂ | r < ‖s‖} := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun m s hs => ?_) hopen
      (fun m s hs => ?_)
    · have : s ≠ 0 := norm_pos_iff.1 (hr.trans hs)
      exact ((differentiableAt_inv this).pow _).const_mul _ |>.differentiableWithinAt
    · rw [norm_mul, norm_pow, norm_inv]
      have hs' : ‖s‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr (le_of_lt hs)
      have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
      calc _ ≤ (C * (r / 2) ^ m) * (r⁻¹) ^ (m + 1) := by gcongr; exact hC m
        _ = C * r⁻¹ * ((r / 2) * r⁻¹) ^ m := by rw [mul_pow]; ring
        _ = _ := by congr 2; field_simp
  exact (key.differentiableAt (hopen.mem_nhds (show r < ‖s₀‖ by
    simp only [r]; linarith))).differentiableWithinAt

theorem measurable_Hhat (hM : SmallMom f g) : Measurable (Hhat f g) :=
  measurable_of_continuousOn_compl_singleton 0 (differentiableOn_Hhat hM).continuousOn

/-- Integrability of `|s|^A |H|` near `0` around one direction. -/
theorem local_int (h : Nice f g R) (hM : SmallMom f g) {E : Set ℂ} {R' : ℝ} (hRR : R ≤ R')
    (hexc : IsExc (fun X => ∫ x, X (f x) * g x) E R') {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ A : ℕ, IntegrableOn (fun s : ℂ => ‖s‖ ^ A * ‖Hhat f g s‖)
      {s | 0 < ‖s‖ ∧ ‖s‖ < ε ∧ ‖s / ‖s‖ - u‖ < ε} := by
  obtain ⟨hE, hEQ, hR'0, hth⟩ := hexc
  obtain ⟨c, ω, k, hcQ, hωQ, hω0, hc0, hk, hcR, hcone, hcE, ⟨x₀, hx₀, hx₀'⟩, hωu⟩ :=
    choose_params hE hu hR'0
  have hga := goodAngles_ang hk
  have hk0 := ang_pos k
  have hkπ : ang k ≤ Real.pi := by linarith [ang_le hk, Real.pi_pos]
  have hk0' := ang_pos (k + 1)
  have hkπ' : ang (k + 1) ≤ Real.pi := by rw [ang_succ]; linarith
  obtain ⟨M, F, G, R₁, e, hF, hG, hloc, he, hfar, hid⟩ := thimble_data h hkπ
    (hth 0 ω c (zero_mem KZ.Qbar) hωQ hω0 hcQ hcR _ _ hga hcE)
  set V := reg 0 ω c (-ang k) (ang k) with hV
  have hVo : IsOpen V := isOpen_reg 0 ω c hkπ
  have hV0 : (0 : ℂ) ∉ V := by
    intro h0
    have h0' : mob c (ω * (0 - 0)) ∈ openCone _ _ := h0
    simp [mob, openCone] at h0'
  have hcω : 0 < ‖c‖ * ‖ω‖ := mul_pos (norm_pos_iff.2 hc0) (norm_pos_iff.2 hω0)
  have hcωR : ‖c‖ * ‖ω‖ * R ≤ 1 / 2 := by
    rw [norm_zero, add_zero] at hcR
    have : ‖c‖ * ‖ω‖ * R ≤ ‖c‖ * ‖ω‖ * R' := by gcongr
    nlinarith [norm_nonneg c]
  -- `e = Hhat` on `V`
  have heH : EqOn e (Hhat f g) V := by
    let z₀ : ℂ := ω⁻¹ * (x₀ / (1 + c * x₀))
    have hx₀c : (x₀ : ℂ) ∈ openCone (-ang k) (ang k) := by
      rw [mem_openCone_symm hk0.le hkπ, Complex.norm_real, Real.norm_of_nonneg hx₀.le,
        Complex.ofReal_re]
      nlinarith [cos_ang_lt_one k]
    have hωz : ω * z₀ = x₀ / (1 + c * x₀) := mul_inv_cancel_left₀ hω0 _
    have hz₀V : z₀ ∈ V := by
      change mob c (ω * (z₀ - 0)) ∈ openCone (-ang k) (ang k)
      rw [sub_zero, hωz, mob_of_div (hcone _ hx₀c)]
      exact hx₀c
    have hz3 : 3 / 4 < ‖c * (ω * (z₀ - 0))‖ := by
      rw [sub_zero, hωz, mul_div_assoc']; exact hx₀'
    have hz₀R : R < ‖z₀‖ := by
      rw [sub_zero, norm_mul, norm_mul, ← mul_assoc] at hz3
      by_contra hle
      have : ‖c‖ * ‖ω‖ * ‖z₀‖ ≤ ‖c‖ * ‖ω‖ * R := by gcongr; exact not_lt.1 hle
      linarith
    have hev : e =ᶠ[𝓝 z₀] Hhat f g := by
      have hfo : farPart 0 ω c (-ang k) (ang k) R R₁ ∈ 𝓝 z₀ := by
        refine inter_mem (hVo.mem_nhds hz₀V) ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz₀R,
          (isOpen_lt continuous_const (show Continuous fun s : ℂ => ‖c * (ω * (s - 0))‖ by
            fun_prop)).mem_nhds hz3] with s h1 h2
        exact ⟨h1, Or.inr h2⟩
      filter_upwards [hfo] with s hs
      rw [hfar hs, Hhat_eq_Phi h hs.2.1]
    exact (he.analyticOnNhd hVo).eqOn_of_preconnected_of_eventuallyEq
      (((differentiableOn_Hhat hM).mono fun s hs => by
        rintro (rfl : s = 0); exact hV0 hs).analyticOnNhd hVo)
      (isPreconnected_reg hω0 (by linarith) hkπ hcone) hz₀V hev
  -- the sector
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (1 / (2 * (‖c‖ * ‖ω‖))) by
    positivity)
  set ρ : ℝ := (q : ℝ) with hρ
  have hρ1 : ρ ≤ 1 := hq1.le.trans (min_le_left _ _)
  have hρc : ‖c‖ * ‖ω‖ * ρ ≤ 1 / 2 := by
    have := hq1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set κ := Real.cos (ang (k + 1)) with hκ
  have hden : ∀ s : ℂ, ‖s‖ ≤ ρ → 1 - c * (ω * s) ≠ 0 := by
    intro s hs h0
    have h1 : ‖c * (ω * s)‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hs hcω.le).trans hρc
    rw [← sub_eq_zero.1 h0, norm_one] at h1
    norm_num at h1
  let S : Set ℂ := {s | κ * ‖mob c (ω * s)‖ < (mob c (ω * s)).re ∧ ‖s‖ < ρ}
  have hSsa : Geo.SA ∅ (fun s => s ∈ S) := by
    have s1 := sa_qbar (X := ℂ) hcQ
    have s2 := sa_qbar (X := ℂ) hωQ
    have s3 := sa_cos_ang (X := ℂ) (k + 1)
    simp only [S, mem_ofPred_eq, mob, hκ, hρ]
    sadef
  have hSo : IsOpen S := by
    have : S = reg 0 ω c (-ang (k + 1)) (ang (k + 1)) ∩ ball 0 ρ := by
      ext s
      simp only [S, reg, mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff, sub_zero]
      rw [mem_openCone_symm hk0'.le hkπ']
    rw [this]
    exact (isOpen_reg 0 ω c hkπ').inter isOpen_ball
  have hmob0 : ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ ρ → mob c (ω * s) ≠ 0 := fun s h0 hs =>
    div_ne_zero (mul_ne_zero hω0 h0) (hden s hs)
  have hSne : ∀ s ∈ S, s ≠ 0 := by
    rintro s hs rfl
    have := hs.1
    simp [mob] at this
  have hKV : ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ ρ → κ * ‖mob c (ω * s)‖ ≤ (mob c (ω * s)).re → s ∈ V := by
    intro s h0 hs h1
    rw [hV]
    simp only [reg, mem_ofPred_eq]
    rw [sub_zero, mem_openCone_symm hk0.le hkπ]
    refine lt_of_lt_of_le ?_ h1
    have := norm_pos_iff.2 (hmob0 s h0 hs)
    exact mul_lt_mul_of_pos_right (cos_ang_lt_succ hk) this
  have hSV : S ⊆ V := fun s hs => hKV s (hSne s hs) hs.2.le hs.1.le
  have hSb : Bornology.IsBounded S := isBounded_ball.subset
    (fun s hs => mem_ball_zero_iff.2 hs.2 : S ⊆ ball 0 ρ)
  have hFm := measurable_of_sa hF
  have hGm := measurable_of_sa hG
  obtain ⟨w₀, hw₀, hw⟩ := tame_on hF hG (a := 0) (zero_mem KZ.Qbar) hSsa (ρ := ρ)
    (fun s hs => by rw [sub_zero]; exact hs.2.le) (fun r hr => by
      let K : Set ℂ := {s | s ∈ closedBall (0 : ℂ) ρ ∩ {s | r ≤ ‖s‖} ∧
        0 ≤ (mob c (ω * s)).re - κ * ‖mob c (ω * s)‖}
      have hKcl : IsCompact (closedBall (0 : ℂ) ρ ∩ {s | r ≤ ‖s‖}) :=
        (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
      have hcon : ContinuousOn (fun s => (mob c (ω * s)).re - κ * ‖mob c (ω * s)‖)
          (closedBall (0 : ℂ) ρ ∩ {s | r ≤ ‖s‖}) := by
        have h1 : ContinuousOn (fun s => mob c (ω * s)) (closedBall (0 : ℂ) ρ ∩ {s | r ≤ ‖s‖}) := by
          intro s hs
          exact ((continuousAt_mob (hden s (mem_closedBall_zero_iff.1 hs.1))).comp
            (f := fun s => ω * s) (by fun_prop)).continuousWithinAt
        exact (Complex.continuous_re.comp_continuousOn h1).sub (continuousOn_const.mul h1.norm)
      have hK : IsCompact K := hcon.preimage_isClosed_of_isClosed hKcl.isClosed isClosed_Ici
        |> fun h1 => hKcl.of_isClosed_subset h1 inter_subset_left
      refine (hloc K hK fun s hs => ?_).mono_set (preimage_mono fun s hs => ?_)
      · have h0 : 0 < ‖s‖ := hr.trans_le hs.1.2
        exact hKV s (norm_pos_iff.1 h0) (mem_closedBall_zero_iff.1 hs.1.1) (by linarith [hs.2])
      · have h2 : r ≤ ‖s - 0‖ := hs.2
        rw [sub_zero] at h2
        exact ⟨⟨mem_closedBall_zero_iff.2 hs.1.2.le, h2⟩, by
          have := hs.1.1; exact sub_nonneg.2 this.le⟩)
  obtain ⟨A, hA⟩ := exists_nat_ge (w₀ - 1)
  have hSm := hSo.measurableSet
  have hint : IntegrableOn (fun s => ((‖s‖ ^ A : ℝ) : ℂ) * e s) S := by
    refine integrableOn_weighted hSo hSb hFm (he.continuousOn.mono hSV)
      (fun φ h1 h2 h3 => hid φ h1 h2 (h3.trans hSV)) (W := fun s => ‖s‖ ^ A)
      (by fun_prop) (fun s _ => by positivity) ?_ ?_ ?_
    · exact ((continuous_norm.pow A).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) ρ)).mono_set fun s hs => mem_closedBall_zero_iff.2 hs.2.le
    · have h1 := (integrableOn_Phi h.meas_f h.bd h.int_g (isCompact_closedBall (0 : ℂ) ρ)).mono_set
        (fun s hs => mem_closedBall_zero_iff.2 hs.2.le : S ⊆ _)
      refine Integrable.mono' h1.norm ((by fun_prop : Continuous fun s : ℂ => ‖s‖ ^ A).aestronglyMeasurable.mul
        h1.1.norm) ((ae_restrict_iff' hSm).2 (ae_of_all _ fun s hs => ?_))
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (hs.2.le.trans hρ1))
    · refine Integrable.mono' hw ((hFm.norm.pow_const A).mul hGm.norm).aestronglyMeasurable
        ((ae_restrict_iff' (hFm hSm)).2 (ae_of_all _ fun u hu => ?_))
      have hu' : F u ∈ S := hu
      rw [Real.norm_of_nonneg (by positivity), sub_zero]
      gcongr
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 (hSne _ hu')) (hu'.2.le.trans hρ1) hA
  -- the neighbourhood of the direction
  have hcv : ContinuousAt (fun p : ℝ × ℂ =>
      (ω * p.2 / (1 - c * (ω * (p.1 * p.2)))).re - κ * ‖ω * p.2 / (1 - c * (ω * (p.1 * p.2)))‖)
      (0, u) := by
    have h1 : ContinuousAt (fun p : ℝ × ℂ => ω * p.2 / (1 - c * (ω * (p.1 * p.2)))) (0, u) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    exact (Complex.continuous_re.continuousAt.comp h1).sub (continuousAt_const.mul h1.norm)
  have hpos : ∀ᶠ p : ℝ × ℂ in 𝓝 (0, u), 0 <
      (ω * p.2 / (1 - c * (ω * (p.1 * p.2)))).re - κ * ‖ω * p.2 / (1 - c * (ω * (p.1 * p.2)))‖ := by
    refine hcv.eventually_const_lt ?_
    simpa using hωu
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hpos
  refine ⟨min ε ρ, by positivity, (min_le_right _ _).trans hρ1, A, ?_⟩
  have hint' : IntegrableOn (fun s : ℂ => ‖s‖ ^ A * ‖Hhat f g s‖) S := by
    refine IntegrableOn.congr_fun (Integrable.norm hint) (fun s hs => ?_) hSm
    simp only [norm_mul, Complex.norm_real]
    rw [heH (hSV hs), Real.norm_of_nonneg (by positivity)]
  refine hint'.mono_set fun s ⟨h1, h2, h3⟩ => ?_
  refine ⟨?_, h2.trans_le (min_le_right _ _)⟩
  have h4 := hεs (y := (‖s‖, s / ‖s‖)) (by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simp only [Real.dist_eq, sub_zero, abs_norm]; exact h2.trans_le (min_le_left _ _)
    · rw [dist_eq_norm]; exact h3.trans_le (min_le_left _ _))
  have hne : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  simp only [mul_div_cancel₀ s hne] at h4
  have h5 : mob c (ω * s) = ((‖s‖ : ℝ) : ℂ) * (ω * (s / ‖s‖) / (1 - c * (ω * s))) := by
    rw [mob]; field_simp
  rw [h5, norm_mul, Complex.norm_real, norm_norm, Complex.re_ofReal_mul]
  nlinarith

/-- Integrability of `|s|^A |H|` on a punctured ball. -/
theorem global_int (h : Nice f g R) (hM : SmallMom f g) {E : Set ℂ} {R' : ℝ} (hRR : R ≤ R')
    (hexc : IsExc (fun X => ∫ x, X (f x) * g x) E R') :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : ℕ, IntegrableOn (fun s : ℂ => ‖s‖ ^ A * ‖Hhat f g s‖)
      {s | 0 < ‖s‖ ∧ ‖s‖ < ρ} := by
  let p : Set ℂ → Prop := fun T => ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ A : ℕ,
    IntegrableOn (fun s : ℂ => ‖s‖ ^ A * ‖Hhat f g s‖) {s | 0 < ‖s‖ ∧ ‖s‖ < ρ ∧ s / ‖s‖ ∈ T}
  have hmeas : AEStronglyMeasurable (Hhat f g) volume := by
    exact (measurable_Hhat hM).aestronglyMeasurable
  have hmono : ∀ (T : Set ℂ) (ρ ρ' : ℝ) (A B : ℕ), ρ' ≤ ρ → ρ' ≤ 1 → A ≤ B →
      IntegrableOn (fun s : ℂ => ‖s‖ ^ A * ‖Hhat f g s‖) {s | 0 < ‖s‖ ∧ ‖s‖ < ρ ∧ s / ‖s‖ ∈ T} →
      IntegrableOn (fun s : ℂ => ‖s‖ ^ B * ‖Hhat f g s‖)
        {s | 0 < ‖s‖ ∧ ‖s‖ < ρ' ∧ s / ‖s‖ ∈ T} := by
    intro T ρ ρ' A B h1 h1' h2 h3
    have h4 : IntegrableOn (fun s : ℂ => ‖s‖ ^ A * ‖Hhat f g s‖)
        ({s | 0 < ‖s‖ ∧ ‖s‖ < ρ ∧ s / ‖s‖ ∈ T} ∩ ball 0 ρ') := h3.mono_set inter_subset_left
    have h5 : {s : ℂ | 0 < ‖s‖ ∧ ‖s‖ < ρ' ∧ s / ‖s‖ ∈ T} ⊆
        {s | 0 < ‖s‖ ∧ ‖s‖ < ρ ∧ s / ‖s‖ ∈ T} ∩ ball 0 ρ' := fun s hs =>
      ⟨⟨hs.1, hs.2.1.trans_le h1, hs.2.2⟩, mem_ball_zero_iff.2 hs.2.1⟩
    refine IntegrableOn.mono_set ?_ h5
    have h6 : ∀ᵐ s ∂(volume.restrict ({s : ℂ | 0 < ‖s‖ ∧ ‖s‖ < ρ ∧ s / ‖s‖ ∈ T} ∩ ball 0 ρ')),
        ‖s‖ < ρ' := by
      refine ae_mono (Measure.restrict_mono inter_subset_right le_rfl) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with s hs using mem_ball_zero_iff.1 hs
    refine Integrable.mono' h4 ((by fun_prop : Continuous fun s : ℂ => ‖s‖ ^ B).aestronglyMeasurable.mul
      hmeas.restrict.norm) ?_
    filter_upwards [h6] with s hs
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr ?_ * _
    exact pow_le_pow_of_le_one (norm_nonneg _) (hs.le.trans h1') h2
  have hp : p (sphere (0 : ℂ) 1) := by
    refine (isCompact_sphere (0 : ℂ) 1).induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, le_rfl, 0, by simp⟩
    · rintro s t hst ⟨ρ, h1, h1', A, h2⟩
      exact ⟨ρ, h1, h1', A, h2.mono_set fun x hx => ⟨hx.1, hx.2.1, hst hx.2.2⟩⟩
    · rintro s t ⟨ρ, h1, h1', A, h2⟩ ⟨ρ', h3, h3', B, h4⟩
      refine ⟨min ρ ρ', lt_min h1 h3, (min_le_left _ _).trans h1', max A B, ?_⟩
      have h5 := hmono s ρ (min ρ ρ') A (max A B) (min_le_left _ _)
        ((min_le_left _ _).trans h1') (le_max_left _ _) h2
      have h6 := hmono t ρ' (min ρ ρ') B (max A B) (min_le_right _ _)
        ((min_le_left _ _).trans h1') (le_max_right _ _) h4
      refine (h5.union h6).mono_set fun x hx => ?_
      rcases hx.2.2 with h7 | h7
      · exact Or.inl ⟨hx.1, hx.2.1, h7⟩
      · exact Or.inr ⟨hx.1, hx.2.1, h7⟩
    · intro u hu
      obtain ⟨ε, hε, hε1, A, hA⟩ := local_int h hM hRR hexc (mem_sphere_zero_iff_norm.1 hu)
      refine ⟨ball u ε, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε), ε, hε, hε1, A, ?_⟩
      exact hA.mono_set fun s hs => ⟨hs.1, hs.2.1, by
        have := hs.2.2; rwa [mem_ball, dist_eq_norm] at this⟩
  obtain ⟨ρ, h1, -, A, h2⟩ := hp
  refine ⟨ρ, h1, A, h2.mono_set fun s hs => ⟨hs.1, hs.2, ?_⟩⟩
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self hs.1.ne']

/-- `∮ s^m Φ ds = 2πi M_m` on a circle enclosing the values. -/
theorem circle_Phi (h : Nice f g R) {r : ℝ} (hr : R < r) (m : ℕ) :
    ∮ s in C(0, r), s ^ m * Phi volume f g s = (2 * Real.pi * Complex.I) * mom f g m := by
  have hr0 : 0 < r := h.nonneg.trans_lt hr
  have hcm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ => by simp [abs_of_pos hr0]
  have hb : ∀ θ x, r - R ≤ ‖circleMap 0 r θ - f x‖ := fun θ x => by
    have := sub_norm_pos h.bd (s := circleMap 0 r θ) x
    rwa [hcm] at this
  have hfm := h.meas_f
  have hgm := h.meas_g
  simp only [circleIntegral, smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by positivity)]
  have hF : Integrable (Function.uncurry fun (θ : ℝ) (x : Fin N → ℝ) =>
      deriv (circleMap 0 r) θ * (circleMap 0 r θ ^ m * ((circleMap 0 r θ - f x)⁻¹ * g x)))
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) := by
    have hdom : Integrable (fun q : ℝ × (Fin N → ℝ) => (1 : ℝ) * ‖g q.2‖)
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) :=
      Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (integrable_const _) h.int_g.norm
    refine (hdom.const_mul (r * (r ^ m * (r - R)⁻¹))).mono' ?_ (ae_of_all _ fun q => ?_)
    · simp only [deriv_circleMap]
      have hcmm : Measurable (circleMap 0 r) := (continuous_circleMap 0 r).measurable
      exact Measurable.aestronglyMeasurable (by
        unfold Function.uncurry
        have h1 : Measurable fun a : ℝ × (Fin N → ℝ) => circleMap 0 r a.1 :=
          hcmm.comp measurable_fst
        have h2 : Measurable fun a : ℝ × (Fin N → ℝ) => f a.2 := hfm.comp measurable_snd
        have h3 : Measurable fun a : ℝ × (Fin N → ℝ) => g a.2 := hgm.comp measurable_snd
        exact (h1.mul_const _).mul ((h1.pow_const m).mul ((h1.sub h2).inv.mul h3)))
    · simp only [Function.uncurry, deriv_circleMap, norm_mul, norm_pow, hcm, Complex.norm_I,
        mul_one, norm_inv, one_mul]
      have h0 : 0 < r - R := by linarith
      calc _ ≤ r * (r ^ m * ((r - R)⁻¹ * ‖g q.2‖)) := by gcongr; exact hb _ _
        _ = _ := by ring
  have e1 : ∀ θ : ℝ, deriv (circleMap 0 r) θ * (circleMap 0 r θ ^ m *
      Phi volume f g (circleMap 0 r θ)) = ∫ x, deriv (circleMap 0 r) θ *
        (circleMap 0 r θ ^ m * ((circleMap 0 r θ - f x)⁻¹ * g x)) := fun θ => by
    rw [integral_const_mul, integral_const_mul]; rfl
  simp_rw [e1]
  rw [integral_integral_swap hF, mom, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hx : f x ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 ((h.bd x).trans_lt hr)
  have hC := DifferentiableOn.circleIntegral_sub_inv_smul (f := fun s : ℂ => s ^ m) (R := r)
    (c := 0) (by fun_prop) hx
  simp only [circleIntegral, smul_eq_mul] at hC
  rw [intervalIntegral.integral_of_le (by positivity)] at hC
  simp only
  rw [← mul_assoc, ← hC, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only; ring

/-- **Growth theorem**, one-term form. -/
theorem growth_nice (hT : ThimbleThm) (h : Nice f g R) (hM : SmallMom f g) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → mom f g m = 0 := by
  obtain ⟨E, R', hRR, hexc⟩ := hT N f g R h
  obtain ⟨ρ, hρ, A, hA⟩ := global_int h hM hRR hexc
  refine ⟨A + 1, fun m hm => ?_⟩
  have hd := differentiableOn_Hhat hM
  -- the circle integrals do not depend on the radius
  have hcirc : ∀ r : ℝ, 0 < r → ∮ s in C(0, r), s ^ m * Hhat f g s =
      (2 * Real.pi * Complex.I) * mom f g m := by
    intro r hr
    set r' := max r (R + 1) with hr'
    have h1 : ∮ s in C(0, r'), s ^ m * Hhat f g s = ∮ s in C(0, r), s ^ m * Hhat f g s := by
      refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr
        (le_max_left _ _) (s := ∅) countable_empty ?_ ?_
      · intro s hs
        have hs0 : s ≠ 0 := by rintro rfl; exact hs.2 (mem_ball_self hr)
        exact ((continuous_id.pow m).continuousAt.mul (hd.differentiableAt
          (isOpen_compl_singleton.mem_nhds hs0)).continuousAt).continuousWithinAt
      · intro s hs
        have hs0 : s ≠ 0 := by rintro rfl; exact hs.1.2 (mem_closedBall_self hr.le)
        exact (differentiableAt_id.pow m).mul (hd.differentiableAt
          (isOpen_compl_singleton.mem_nhds hs0))
    have hR' : R < r' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hr'0 : 0 < r' := hr.trans_le (le_max_left _ _)
    rw [← h1, ← circle_Phi h hR' m]
    refine circleIntegral.integral_congr hr'0.le fun s hs => ?_
    have : ‖s‖ = r' := mem_sphere_zero_iff_norm.1 hs
    simp only [Hhat_eq_Phi h (this ▸ hR')]
  by_contra hne
  set c := ‖mom f g m‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 hne
  set ρ₁ := min ρ 1 with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min hρ one_pos
  have hHm := measurable_Hhat hM
  -- lower bound on circles
  have hlow : ∀ r ∈ Ioo 0 ρ₁, ENNReal.ofReal (c * r⁻¹) ≤
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (r ^ A * ‖Hhat f g (Complex.polarCoord.symm (r, θ))‖) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
    have hcm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ => by simp [abs_of_pos hr0]
    let J : ℝ → ℂ := fun θ => deriv (circleMap 0 r) θ * (circleMap 0 r θ ^ m *
      Hhat f g (circleMap 0 r θ))
    have hJp : Function.Periodic J (2 * Real.pi) := fun θ => by
      simp only [J, deriv_circleMap, periodic_circleMap 0 r θ]
    have hcont : Continuous fun θ => Hhat f g (circleMap 0 r θ) := by
      refine continuous_iff_continuousAt.2 fun θ => ?_
      have h0 : circleMap 0 r θ ≠ 0 := by rw [← norm_pos_iff, hcm]; exact hr0
      exact ContinuousAt.comp (hd.differentiableAt (isOpen_compl_singleton.mem_nhds h0)).continuousAt
        (continuous_circleMap 0 r).continuousAt
    have h1 : ∫ θ in (-Real.pi)..Real.pi, J θ = (2 * Real.pi * Complex.I) * mom f g m := by
      rw [← hcirc r hr0]
      have := hJp.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at this
      rw [this]; simp only [circleIntegral, smul_eq_mul, J]
    have hJn : ∀ θ, ‖J θ‖ = r ^ (m + 1) * ‖Hhat f g (circleMap 0 r θ)‖ := fun θ => by
      simp only [J, deriv_circleMap, norm_mul, norm_pow, hcm, Complex.norm_I]; ring
    have hi : IntegrableOn (fun θ => ‖Hhat f g (circleMap 0 r θ)‖) (Ioo (-Real.pi) Real.pi) :=
      (hcont.norm.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have h2 : 2 * Real.pi * c ≤ r ^ (m + 1) *
        ∫ θ in Ioo (-Real.pi) Real.pi, ‖Hhat f g (circleMap 0 r θ)‖ := by
      have h3 := intervalIntegral.norm_integral_le_integral_norm (f := J)
        (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]) (μ := volume)
      rw [h1] at h3
      simp only [hJn] at h3
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo] at h3
      refine le_trans (le_of_eq ?_) h3
      simp [hc, abs_of_pos Real.pi_pos]
    have h4 : ∀ θ, Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := fun θ => by
      rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
      push_cast; ring
    simp_rw [h4]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ fun θ => by
      positivity), ← ENNReal.ofReal_mul hr0.le, integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    set I := ∫ θ in Ioo (-Real.pi) Real.pi, ‖Hhat f g (circleMap 0 r θ)‖
    have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
    have h5 : c ≤ r ^ (m + 1) * I := by
      refine le_trans ?_ h2
      nlinarith [Real.two_le_pi]
    calc c * r⁻¹ ≤ (r ^ (m + 1) * I) * r⁻¹ := by gcongr
      _ = r ^ m * I := by rw [pow_succ]; field_simp
      _ ≤ r ^ (A + 1) * I := by gcongr ?_ * _; exact pow_le_pow_of_le_one hr0.le hr1 hm
      _ = r * (r ^ A * I) := by ring
  -- polar coordinates
  let S : Set ℂ := {s | 0 < ‖s‖ ∧ ‖s‖ < ρ}
  have hSm : MeasurableSet S := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hfin : ∫⁻ s in S, ENNReal.ofReal (‖s‖ ^ A * ‖Hhat f g s‖) < ⊤ := by
    have := hA.2
    rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => by positivity)] at this
  rw [← lintegral_indicator hSm, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target] at hfin
  have hmeas2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
      S.indicator (fun s => ENNReal.ofReal (‖s‖ ^ A * ‖Hhat f g s‖))
        (Complex.polarCoord.symm p) := by
    have h1 : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
      simp only [Complex.polarCoord_symm_apply]; fun_prop
    have h2 : Measurable (S.indicator fun s => ENNReal.ofReal (‖s‖ ^ A * ‖Hhat f g s‖)) :=
      (((measurable_norm.pow_const A).mul hHm.norm).ennreal_ofReal).indicator hSm
    exact measurable_fst.ennreal_ofReal.mul (h2.comp h1)
  simp only [smul_eq_mul] at hfin
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas2.aemeasurable] at hfin
  have hfin2 : ∫⁻ r in Ioo 0 ρ₁, ENNReal.ofReal (c * r⁻¹) < ⊤ := by
    refine lt_of_le_of_lt ?_ hfin
    refine le_trans ?_ (lintegral_mono_set (s := Ioo 0 ρ₁) fun r hr => hr.1)
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => (hlow r hr).trans (le_of_eq ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ => ?_
    have hnr : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm]; exact abs_of_pos hr.1
    rw [indicator_of_mem (show Complex.polarCoord.symm (r, θ) ∈ S from
      ⟨by rw [hnr]; exact hr.1, by rw [hnr]; exact hr.2.trans_le (min_le_left _ _)⟩), hnr]
  have hint : IntegrableOn (fun r : ℝ => c * r⁻¹) (Ioo 0 ρ₁) := by
    refine ⟨(measurable_inv.const_mul c).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioo).2
      (ae_of_all _ fun r hr => mul_nonneg hc0.le (inv_nonneg.2 hr.1.le)))]
    exact hfin2
  have hint2 : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 0 ρ₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hρ₁0.le]
    refine IntegrableOn.congr_fun (Integrable.const_mul hint c⁻¹) (fun r _ => ?_) measurableSet_Ioo
    exact inv_mul_cancel_left₀ hc0.ne' _
  rw [intervalIntegrable_inv_iff] at hint2
  rcases hint2 with h1 | h1
  · exact hρ₁0.ne h1
  · exact h1 left_mem_uIcc

end SemialgMoments

end
