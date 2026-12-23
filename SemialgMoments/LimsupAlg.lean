module

public import SemialgMoments.PairThms

/-!
# The upper limit `limsup |M_m|^{1/m}` is algebraic (paper, Theorem 1.8, last sentence)

If the circle `|s| = ρ` misses the exceptional set of the thimble theorem, the germ
`Σ M_m s^{-m-1}` continues across every point of the circle, hence to `|s| > ρ - δ`, and the moments
are `O(r^m)` with `r < ρ`.
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-- A cone through `p ≠ 0` missing a finite set, whose axis `ω⁻¹` points outwards at `p`. -/
theorem exists_cone_outward {E : Set ℂ} (hE : E.Finite) {p : ℂ} (hp : p ∉ E) (hp0 : p ≠ 0) :
    ∃ (a ω : ℂ) (k : ℕ), a ∈ KZ.Qbar ∧ ω ∈ KZ.Qbar ∧ ω ≠ 0 ∧ 2 ≤ k ∧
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

/-- The germ `Σ M_m s^{-m-1}` is holomorphic on `|s| > ρ` if `M_m = O(r^m)` for all `r > ρ`. -/
theorem differentiableOn_Hhat_of_bound {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : ∀ r, ρ < r → ∃ C : ℝ, ∀ m, ‖mom f g m‖ ≤ C * r ^ m) :
    DifferentiableOn ℂ (Hhat f g) {s | ρ < ‖s‖} := by
  intro s₀ hs₀
  have hs₀ : ρ < ‖s₀‖ := hs₀
  obtain ⟨r, hr1, hr2⟩ := exists_between hs₀
  obtain ⟨q, hq1, hq2⟩ := exists_between hr1
  have hr : 0 < r := hρ.trans_lt hr1
  have hq : 0 < q := hρ.trans_lt hq1
  obtain ⟨C, hC⟩ := hM q hq1
  have hopen : IsOpen {s : ℂ | r < ‖s‖} := isOpen_lt continuous_const continuous_norm
  have hsum : Summable fun m : ℕ => C * r⁻¹ * (q * r⁻¹) ^ m :=
    (summable_geometric_of_lt_one (by positivity)
      (by rw [← div_eq_mul_inv]; exact (div_lt_one hr).2 hq2)).mul_left _
  have key : DifferentiableOn ℂ (Hhat f g) {s : ℂ | r < ‖s‖} := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun m s hs => ?_) hopen
      (fun m s hs => ?_)
    · have : s ≠ 0 := norm_pos_iff.1 (hr.trans hs)
      exact ((differentiableAt_inv this).pow _).const_mul _ |>.differentiableWithinAt
    · rw [norm_mul, norm_pow, norm_inv]
      have hs' : ‖s‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr (le_of_lt hs)
      have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
      calc _ ≤ (C * q ^ m) * (r⁻¹) ^ (m + 1) := by gcongr; exact hC m
        _ = _ := by rw [mul_pow]; ring
  exact (key.differentiableAt (hopen.mem_nhds hr2)).differentiableWithinAt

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
    (hth b ω 0 hb hω hω0 (zero_mem KZ.Qbar) (by simp) _ _ (goodAngles_ang hk) hmiss)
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

/-- Two local extensions agree. -/
theorem extensions_agree {H h₁ h₂ : ℂ → ℂ} {ρ δ : ℝ} (hρ : 0 < ρ) {p q : ℂ} (hq : ‖q‖ = ρ)
    (hd1 : DifferentiableOn ℂ h₁ (ball p δ)) (hd2 : DifferentiableOn ℂ h₂ (ball q δ))
    (h1 : ∀ s ∈ ball p δ, ρ < ‖s‖ → h₁ s = H s) (h2 : ∀ s ∈ ball q δ, ρ < ‖s‖ → h₂ s = H s)
    (hqp : q ∈ ball p δ) : EqOn h₁ h₂ (ball p δ ∩ ball q δ) := by
  have hδ : 0 < δ := dist_nonneg.trans_lt hqp
  have ho : IsOpen (ball p δ ∩ ball q δ) := isOpen_ball.inter isOpen_ball
  have hmem : ball p δ ∩ ball q δ ∈ 𝓝 q := ho.mem_nhds ⟨hqp, mem_ball_self hδ⟩
  have hc : Tendsto (fun t : ℝ => (1 + t : ℂ) * q) (𝓝[>] 0) (𝓝 q) := by
    have : ContinuousAt (fun t : ℝ => (1 + t : ℂ) * q) 0 := by fun_prop
    have := this.tendsto
    simp only [Complex.ofReal_zero, add_zero, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hc.eventually hmem).and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  have hn : ρ < ‖(1 + t : ℂ) * q‖ := by
    have : (1 + t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, hq, this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  refine ((hd1.mono inter_subset_left).analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    ((hd2.mono inter_subset_right).analyticOnNhd ho)
    ((convex_ball p δ).inter (convex_ball q δ)).isPreconnected ht ?_
  filter_upwards [ho.mem_nhds ht, (isOpen_lt continuous_const continuous_norm).mem_nhds hn]
    with s hs hs'
  rw [h1 s hs.1 hs', h2 s hs.2 hs']

/-- Local extensions across every point of the circle `|s| = ρ` give a global one. -/
theorem exists_global_extension {H : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hH : DifferentiableOn ℂ H {s | ρ < ‖s‖})
    (hloc : ∀ p : ℂ, ‖p‖ = ρ → ∃ ε : ℝ, 0 < ε ∧ ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball p ε) ∧
      ∀ s ∈ ball p ε, ρ < ‖s‖ → h s = H s) :
    ∃ r, 0 < r ∧ r < ρ ∧ ∃ F : ℂ → ℂ, (∀ s, r ≤ ‖s‖ → DifferentiableAt ℂ F s) ∧
      ∀ s, ρ < ‖s‖ → F s = H s := by
  choose! ε hε h hd heq using hloc
  -- a uniform radius
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : ℂ) ρ)
    (c := fun p : sphere (0 : ℂ) ρ => ball (p : ℂ) (ε p)) (fun _ => isOpen_ball)
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (hε p (by simpa using hp))⟩)
  have hU : ∀ p : ℂ, ‖p‖ = ρ → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball p δ) ∧
      ∀ s ∈ ball p δ, ρ < ‖s‖ → h s = H s := by
    intro p hp
    obtain ⟨⟨q, hq⟩, hpq⟩ := hLeb p (by simpa using hp)
    have hq' : ‖q‖ = ρ := by simpa using hq
    exact ⟨h q, (hd q hq').mono hpq, fun s hs => heq q hq' s (hpq hs)⟩
  choose! k hkd hk using hU
  -- radial projection
  let π : ℂ → ℂ := fun s => (ρ / ‖s‖ : ℝ) * s
  have hπn : ∀ s, s ≠ 0 → ‖π s‖ = ρ := by
    intro s hs
    have : 0 < ‖s‖ := norm_pos_iff.2 hs
    simp only [π]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
  have hπd : ∀ s, s ≠ 0 → dist s (π s) = |‖s‖ - ρ| := by
    intro s hs
    have h0 : 0 < ‖s‖ := norm_pos_iff.2 hs
    have : s - π s = ((1 - ρ / ‖s‖ : ℝ) : ℂ) * s := by simp only [π]; push_cast; ring
    rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nth_rw 2 [← abs_of_pos h0]
    rw [← abs_mul, sub_mul, one_mul, div_mul_cancel₀ _ h0.ne']
  have hπc : ∀ s, s ≠ 0 → ContinuousAt π s := by
    intro s hs
    have : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs
    simp only [π]
    exact ((Complex.continuous_ofReal.continuousAt).comp
      (continuousAt_const.div continuous_norm.continuousAt this)).mul continuousAt_id
  classical
  let F : ℂ → ℂ := fun s => if ρ < ‖s‖ then H s else k (π s) s
  set r := max (ρ / 2) (ρ - δ / 2) with hr
  have hrρ : r < ρ := max_lt (by linarith) (by linarith)
  have hr0 : 0 < r := lt_max_of_lt_left (by positivity)
  refine ⟨r, hr0, hrρ, F, fun s hs => ?_, fun s hs => ite_eq_left hs⟩
  have hρo : IsOpen {s : ℂ | ρ < ‖s‖} := isOpen_lt continuous_const continuous_norm
  by_cases hsρ : ρ < ‖s‖
  · refine (hH.differentiableAt (hρo.mem_nhds hsρ)).congr_of_eventuallyEq ?_
    filter_upwards [hρo.mem_nhds hsρ] with z hz
    exact ite_eq_left hz
  · have hs0 : s ≠ 0 := norm_pos_iff.1 (hr0.trans_le hs)
    have hsd : s ∈ ball (π s) δ := by
      rw [mem_ball, hπd s hs0, abs_lt]
      have := (le_max_right _ _).trans hs
      push Not at hsρ
      constructor <;> linarith
    refine ((hkd _ (hπn s hs0)).differentiableAt (isOpen_ball.mem_nhds hsd)).congr_of_eventuallyEq ?_
    have e1 : ∀ᶠ z in 𝓝 s, π z ∈ ball (π s) δ := (hπc s hs0).eventually (ball_mem_nhds _ hδ)
    have e2 : ∀ᶠ z in 𝓝 s, dist z (π z) < δ :=
      (continuousAt_id.dist (hπc s hs0)).eventually_lt continuousAt_const hsd
    filter_upwards [e1, e2, isOpen_ball.mem_nhds hsd, isOpen_ne.mem_nhds hs0] with z h1 h2 h3 h4
    by_cases hz : ρ < ‖z‖
    · simp only [F]; rw [ite_eq_left hz, hk _ (hπn s hs0) z h3 hz]
    · simp only [F]; rw [ite_eq_right hz]
      exact (extensions_agree hρ (hπn z h4) (hkd _ (hπn s hs0)) (hkd _ (hπn z h4))
        (hk _ (hπn s hs0)) (hk _ (hπn z h4)) h1 ⟨h3, h2⟩).symm

/-- `|M_m| ≤ C r^m` gives `limsup |M_m|^{1/m} ≤ r`. -/
theorem limsupRoot_le {M : ℕ → ℂ} {C r : ℝ} (hr : 0 ≤ r) (hM : ∀ m, ‖M m‖ ≤ C * r ^ m) :
    limsupRoot M ≤ r := by
  set D := max C 1 with hD
  have hD0 : 0 < D := lt_max_of_lt_right one_pos
  have hlim : Tendsto (fun m : ℕ => D ^ (1 / (m : ℝ)) * r) atTop (𝓝 r) := by
    have h1 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h2 := ((Real.continuousAt_const_rpow (b := 0) hD0.ne').tendsto.comp h1).mul_const r
    simpa using h2
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    calc ‖M m‖ ^ (1 / (m : ℝ)) ≤ (D * r ^ m) ^ (1 / (m : ℝ)) := by
          refine Real.rpow_le_rpow (norm_nonneg _) ((hM m).trans ?_) (by positivity)
          gcongr; exact le_max_left _ _
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr,
            mul_one_div_cancel hm0, Real.rpow_one]
  · exact IsCoboundedUnder.of_frequently_ge (a := 0) (Frequently.of_forall fun m => by positivity)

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

/-- The absolute value of an algebraic number is algebraic. -/
theorem isAlgebraic_norm {e : ℂ} (he : IsAlgebraic ℚ e) : IsAlgebraic ℚ ‖e‖ := by
  have h1 : IsAlgebraic ℚ ((starRingEnd ℂ) e) :=
    he.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)
  have h2 := he.mul h1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
  have h3 : IsAlgebraic ℚ (‖e‖ ^ 2) :=
    (isAlgebraic_algebraMap_iff (R := ℚ) (A := ℂ) Complex.ofReal_injective).1 h2
  exact h3.of_pow two_pos

/-- **Theorem 1.8**, last sentence: `limsup |M_m|^{1/m}` is an algebraic number. -/
theorem theorem_growth_algebraic (P : SemialgPair) : IsAlgebraic ℚ (limsupRoot P.moment) := by
  obtain ⟨M, f, g, R, hn, hm, -⟩ := P.exists_nice
  have hfun : mom f g = P.moment := funext hm
  rw [← hfun]
  have h0 : 0 ≤ limsupRoot (mom f g) := limsupRoot_nonneg (C := ∫ x, ‖g x‖) (R := R) (fun m => by
    rw [mul_comm]; exact norm_moment_le hn.meas_f hn.bd hn.int_g m) hn.nonneg
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact isAlgebraic_zero
  · obtain ⟨E, R', -, hexc⟩ := thimbleThm M f g R hn
    obtain ⟨e, he, hne⟩ := exists_exc_norm_eq hn hexc h
    rw [← hne]
    exact isAlgebraic_norm (mem_algebraicClosure_iff.mp (hexc.2.1 he))

end SemialgMoments

end
