module

public import SemialgMoments.LimsupAlg
public import SemialgMoments.K.Base
public import SemialgMoments.K.PairThms

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`SemialgMoments.LimsupAlg`. -/

open MeasureTheory Metric Set Filter Topology
open_orig Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

namespace SemialgMoments.K

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-- A cone through `p ≠ 0` missing a finite set, whose axis `ω⁻¹` points outwards at `p`. -/
theorem exists_cone_outward {E : Set ℂ} (hE : E.Finite) {p : ℂ} (hp : p ∉ E) (hp0 : p ≠ 0) :
    ∃ (a ω : ℂ) (k : ℕ), a ∈ Qb ∧ ω ∈ Qb ∧ ω ≠ 0 ∧ 2 ≤ k ∧
      p ∈ reg a ω 0 (-ang k) (ang k) ∧ (∀ s ∈ cReg a ω 0 (-ang k) (ang k), s ∉ E) ∧
      0 < (ω * p).re := by
  -- direction
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ e ∈ E, ∀ t : ℝ, 0 ≤ t → e ≠ p + t * (p * (1 + n * Complex.I)) := by
    by_contra hcon
    push Not at hcon
    choose e he t ht hte using hcon
    have hinj : Function.Injective e := by
      intro n m hnm
      have h1 := hte n
      rw [hnm, hte m] at h1
      have h2 : (t m : ℂ) * (1 + m * Complex.I) = t n * (1 + n * Complex.I) := by
        apply mul_left_cancel₀ hp0
        linear_combination h1
      have hr := congrArg Complex.re h2
      have hi := congrArg Complex.im h2
      simp at hr hi
      have : t n ≠ 0 := by
        intro h0
        apply hp
        have := hte n; rw [h0] at this; simp at this
        rw [← this]; exact he n
      rw [hr] at hi
      exact_mod_cast (mul_left_cancel₀ this hi).symm
    exact infinite_range_of_injective hinj (hE.subset (by rintro _ ⟨n, rfl⟩; exact he n))
  have hv1 : (1 + n * Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  set v : ℂ := p * (1 + n * Complex.I) with hv
  have hv0 : v ≠ 0 := mul_ne_zero hp0 hv1
  have hout : 0 < (v⁻¹ * p).re := by
    have : v⁻¹ * p = (1 + n * Complex.I)⁻¹ := by rw [hv]; field_simp
    rw [this, Complex.inv_re]
    have : 0 < Complex.normSq (1 + n * Complex.I) := Complex.normSq_pos.2 hv1
    have h1 : (1 + n * Complex.I : ℂ).re = 1 := by simp
    rw [h1]; positivity
  have hray : ∀ e ∈ E, (v⁻¹ * (e - p)).re < ‖v⁻¹ * (e - p)‖ := by
    intro e he
    refine (Complex.re_le_norm _).lt_of_ne fun h => ?_
    have h1 : v⁻¹ * (e - p) = ((‖v⁻¹ * (e - p)‖ : ℝ) : ℂ) := by
      have h2 : (v⁻¹ * (e - p)).im = 0 := by
        by_contra h2
        exact (re_lt_norm_of_im_ne h2).ne h
      rw [← h]
      exact Complex.ext (by simp) (by simpa using h2)
    refine hn e he _ (norm_nonneg (v⁻¹ * (e - p))) ?_
    rw [← h1, mul_comm, ← mul_assoc, mul_inv_cancel₀ hv0]; ring
  -- apex on the line
  have e1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ e ∈ E,
      (v⁻¹ * (e - (p - η * v))).re < ‖v⁻¹ * (e - (p - η * v))‖ := by
    rw [Filter.eventually_all_finite hE]
    intro e he
    refine (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_).filter_mono
      nhdsWithin_le_nhds
    simpa using hray e he
  obtain ⟨η, hη, hη0⟩ := (e1.and self_mem_nhdsWithin).exists
  have hη0 : 0 < η := hη0
  set a₀ := p - η * v with ha₀
  have e2 : ∀ᶠ k : ℕ in atTop, (∀ e ∈ E,
      (v⁻¹ * (e - a₀)).re < Real.cos (ang k) * ‖v⁻¹ * (e - a₀)‖) ∧ 2 ≤ k := by
    refine Filter.Eventually.and ?_ (eventually_ge_atTop 2)
    rw [Filter.eventually_all_finite hE]
    intro e he
    have h1 := tendsto_cos_ang.mul_const ‖v⁻¹ * (e - a₀)‖
    rw [one_mul] at h1
    exact h1.eventually_const_lt (hη e he)
  obtain ⟨k, hkE, hk⟩ := e2.exists
  have e3 : ∀ᶠ q : ℂ × ℂ in 𝓝 (v⁻¹, a₀), (∀ e ∈ E,
      (q.1 * (e - q.2)).re < Real.cos (ang k) * ‖q.1 * (e - q.2)‖) ∧
      (Real.cos (ang k) * ‖q.1 * (p - q.2)‖ < (q.1 * (p - q.2)).re ∧ q.1 ≠ 0 ∧
        0 < (q.1 * p).re) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · rw [Filter.eventually_all_finite hE]
      intro e he
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (hkE e he)
    · refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      have : v⁻¹ * (p - a₀) = (η : ℂ) := by
        rw [ha₀, sub_sub_cancel]; field_simp
      simp only [this, Complex.norm_real, Real.norm_of_nonneg hη0.le, Complex.ofReal_re]
      nlinarith [cos_ang_lt_one k]
    · exact (continuousAt_fst.eventually_ne (by simpa using hv0))
    · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) hout
  obtain ⟨⟨ω, a⟩, hωa, hq⟩ := (dense_Qbar.prod dense_Qbar).inter_nhds_nonempty e3
  obtain ⟨hqE, hqp, hω0, hωp⟩ := hq
  have hk0 := ang_pos k
  have hkπ : ang k ≤ Real.pi := by linarith [ang_le hk, Real.pi_pos]
  have hm0 : ∀ t : ℂ, mob 0 t = t := fun t => by simp [mob]
  refine ⟨a, ω, k, hωa.2, hωa.1, hω0, hk, ?_, fun s hs hsE => ?_, hωp⟩
  · change mob 0 (ω * (p - a)) ∈ openCone _ _
    rw [hm0, mem_openCone_symm hk0.le hkπ]; exact hqp
  · have hs' : mob 0 (ω * (s - a)) ∈ closedCone (-ang k) (ang k) := hs
    rw [hm0, mem_closedCone_symm hk0.le hkπ] at hs'
    exact absurd hs'.2 (not_le.2 (hqE s hsE))

/-- Continuation of the germ across a non-exceptional point of the circle `|s| = ρ`. -/
theorem exists_local_extension (hn : Nice f g R) {E : Set ℂ} {R' : ℝ}
    (hexc : IsExc (fun X => ∫ x, X (f x) * g x) E R') {ρ : ℝ}
    (hH : DifferentiableOn ℂ (Hhat f g) {s | ρ < ‖s‖}) {p : ℂ} (hp : p ∉ E) (hp0 : p ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball p ε) ∧
      ∀ s ∈ ball p ε, ρ < ‖s‖ → h s = Hhat f g s := by
  obtain ⟨hE, hEQ, hR'0, hth⟩ := hexc
  obtain ⟨b, ω, k, hb, hω, hω0, hk, hmem, hmiss, hout⟩ := exists_cone_outward hE hp hp0
  have hk0 := ang_pos k
  have hkπ : ang k ≤ Real.pi := by linarith [ang_le hk, Real.pi_pos]
  obtain ⟨M, F, G, R₁, e, hF, hG, hloc, he, hefar, hid⟩ := thimble_data hn hkπ
    (hth b ω 0 hb hω hω0 (zero_mem Qb) (by simp) _ _ (goodAngles_ang hk) hmiss)
  set V := reg b ω 0 (-ang k) (ang k) with hV
  have hVo : IsOpen V := isOpen_reg b ω 0 hkπ
  have hm0 : ∀ t : ℂ, mob 0 t = t := fun t => by simp [mob]
  have hVm : ∀ s, s ∈ V ↔ Real.cos (ang k) * ‖ω * (s - b)‖ < (ω * (s - b)).re := fun s => by
    change mob 0 (ω * (s - b)) ∈ openCone _ _ ↔ _
    rw [hm0, mem_openCone_symm hk0.le hkπ]
  have hω1 : 0 < ‖ω‖ := norm_pos_iff.2 hω0
  have hnh : V ∩ {s | 0 < (ω * s).re} ∈ 𝓝 p :=
    inter_mem (hVo.mem_nhds hmem) ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hout)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnh
  refine ⟨ε, hε, e, he.mono fun s hs => (hball hs).1, fun s hs hsρ => ?_⟩
  obtain ⟨hsV, hsω⟩ := hball hs
  have hsω : 0 < (ω * s).re := hsω
  have hsV' := (hVm s).1 hsV
  -- the ray from `s` to infinity
  set γ : ℝ → ℂ := fun t => s + ω⁻¹ * t with hγ
  have hγV : ∀ t : ℝ, 0 ≤ t → γ t ∈ V := by
    intro t ht
    rw [hVm]
    have h1 : ω * (γ t - b) = ω * (s - b) + t := by simp only [hγ]; field_simp; ring
    rw [h1, Complex.add_re, Complex.ofReal_re]
    have h2 := norm_add_le (ω * (s - b)) (t : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg ht] at h2
    have h3 := cos_ang_lt_one k
    have h4 := cos_ang_pos hk
    have h5 := mul_le_mul_of_nonneg_left h2 h4.le
    nlinarith
  have hγn : ∀ t : ℝ, 0 ≤ t → ‖s‖ ≤ ‖γ t‖ := by
    intro t ht
    have h1 : ω * γ t = ω * s + t := by simp only [hγ]; field_simp
    have h2 : ‖ω * s‖ ≤ ‖ω * γ t‖ := by
      rw [h1]
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      nlinarith [mul_nonneg hsω.le ht]
    rw [norm_mul, norm_mul] at h2
    exact le_of_mul_le_mul_left h2 hω1
  have hpre : IsPreconnected (γ '' Ici 0) :=
    isPreconnected_Ici.image _ (by simp only [hγ]; fun_prop)
  set T := ‖ω‖ * (max R R₁ + 1 + ‖s‖ + |max R R₁|) with hT
  have hT0 : 0 ≤ T := by
    have := neg_abs_le (max R R₁)
    have := norm_nonneg s
    rw [hT]; apply mul_nonneg hω1.le; linarith
  have hTn : max R R₁ < ‖γ T‖ := by
    have h1 : ‖ω⁻¹ * (T : ℂ)‖ = max R R₁ + 1 + ‖s‖ + |max R R₁| := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT0, hT]
      field_simp
    have h2 := norm_sub_le (γ T) s
    have h3 : γ T - s = ω⁻¹ * T := by simp only [hγ]; ring
    rw [h3, h1] at h2
    linarith [abs_nonneg (max R R₁)]
  have hev : e =ᶠ[𝓝 (γ T)] Hhat f g := by
    filter_upwards [hVo.mem_nhds (hγV T hT0), (isOpen_lt continuous_const continuous_norm).mem_nhds
      hTn] with z h1 h2
    have h2 : max R R₁ < ‖z‖ := h2
    rw [Hhat_eq_Phi hn ((le_max_left _ _).trans_lt h2)]
    exact hefar ⟨h1, (le_max_left _ _).trans_lt h2, Or.inl ((le_max_right _ _).trans_lt h2)⟩
  have hρo : IsOpen {s : ℂ | ρ < ‖s‖} := isOpen_lt continuous_const continuous_norm
  have := ((he.analyticOnNhd hVo).mono (s := γ '' Ici 0) (by
      rintro _ ⟨t, ht, rfl⟩; exact hγV t ht)).eqOn_of_preconnected_of_eventuallyEq
    ((hH.analyticOnNhd hρo).mono (by
      rintro _ ⟨t, ht, rfl⟩; exact hsρ.trans_le (hγn t ht))) hpre ⟨T, hT0, rfl⟩ hev
    ⟨0, self_mem_Ici, rfl⟩
  simpa [hγ] using this

/-- The circle `|s| = limsup |M_m|^{1/m}` meets the exceptional set. -/
theorem exists_exc_norm_eq (hn : Nice f g R) {E : Set ℂ} {R' : ℝ}
    (hexc : IsExc (fun X => ∫ x, X (f x) * g x) E R') (hpos : 0 < limsupRoot (mom f g)) :
    ∃ e ∈ E, ‖e‖ = limsupRoot (mom f g) := by
  by_contra hcon
  push Not at hcon
  set ρ := limsupRoot (mom f g) with hρ
  have hb : ∀ m, ‖mom f g m‖ ≤ (∫ x, ‖g x‖) * R ^ m := fun m => by
    rw [mul_comm]; exact norm_moment_le hn.meas_f hn.bd hn.int_g m
  have hH := differentiableOn_Hhat_of_bound (f := f) (g := g) hpos.le fun r hr => by
    obtain ⟨C, -, hC⟩ := bound_of_limsupRoot_lt hb hn.nonneg hr
    exact ⟨C, hC⟩
  obtain ⟨r, hr0, hrρ, F, hF, hFH⟩ := exists_global_extension hpos hH fun p hp =>
    exists_local_extension hn hexc hH (fun h => hcon p h hp) (norm_pos_iff.1 (hp ▸ hpos))
  have hFc : ContinuousOn F (sphere 0 r) := fun s hs =>
    (hF s (by rw [mem_sphere_zero_iff_norm.1 hs])).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hFc
  set T := max R ρ + 1 with hT
  have hTR : R < T := by have := le_max_left R ρ; linarith
  have hTρ : ρ < T := by have := le_max_right R ρ; linarith
  have key : ∀ m, ‖mom f g m‖ ≤ (r * B) * r ^ m := by
    intro m
    have h1 : ∮ s in C(0, T), s ^ m * F s = (2 * Real.pi * Complex.I) * mom f g m := by
      rw [← circle_Phi hn hTR m]
      refine circleIntegral.integral_congr (by linarith) fun s hs => ?_
      have : ‖s‖ = T := mem_sphere_zero_iff_norm.1 hs
      rw [hFH s (by rw [this]; exact hTρ), Hhat_eq_Phi hn (by rw [this]; exact hTR)]
    have hdiff : ∀ s, r ≤ ‖s‖ → DifferentiableAt ℂ (fun s => s ^ m * F s) s := fun s hs =>
      (differentiableAt_pow m).mul (hF s hs)
    have h2 := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := 0) hr0
      (hrρ.trans hTρ).le (f := fun s => s ^ m * F s) countable_empty
      (fun s hs => (hdiff s (by simpa using hs.2)).continuousAt.continuousWithinAt)
      (fun s hs => hdiff s (by
        have := hs.1.2
        simp only [mem_closedBall, dist_zero_right, not_le] at this; exact this.le))
    rw [h1] at h2
    have h3 := circleIntegral.norm_integral_le_of_norm_le_const (f := fun s => s ^ m * F s)
      (c := 0) hr0.le (C := r ^ m * B) fun s hs => by
        rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.1 hs]
        gcongr; exact hB s hs
    rw [← h2, norm_mul] at h3
    have h4 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [h4] at h3
    have h5 : 0 < 2 * Real.pi := by positivity
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) h5
    ring
  exact absurd (limsupRoot_le hr0.le key) (not_le.2 hrρ)

/-- `k` contains the absolute values of the elements of `k(i)`. -/
theorem norm_mem_KR {z : ℂ} (hz : z ∈ Qb) : ‖z‖ ∈ KR := mem_KR.2 (Geo.SA.norm (mem_Qb.1 hz))

/-- **Theorem 1.8**, last sentence: `limsup |M_m|^{1/m}` lies in `k`. -/
theorem theorem_growth_algebraic (P : SemialgPair KR) : limsupRoot P.moment ∈ KR := by
  obtain ⟨M, f, g, R, hn, hm, -⟩ := P.exists_nice
  have hfun : mom f g = P.moment := funext hm
  rw [← hfun]
  have h0 : 0 ≤ limsupRoot (mom f g) := limsupRoot_nonneg (C := ∫ x, ‖g x‖) (R := R) (fun m => by
    rw [mul_comm]; exact norm_moment_le hn.meas_f hn.bd hn.int_g m) hn.nonneg
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact zero_mem _
  · obtain ⟨E, R', -, hexc⟩ := thimbleThm M f g R hn
    obtain ⟨e, he, hne⟩ := exists_exc_norm_eq hn hexc h
    rw [← hne]
    exact norm_mem_KR (hexc.2.1 he)

end SemialgMoments.K

end
