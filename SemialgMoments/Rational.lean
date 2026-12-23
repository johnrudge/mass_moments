module

public import SemialgMoments.Principal
public import SemialgMoments.Bridge
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# Theorems 1.2 and 1.4 for nice pairs: rational germs, and vanishing moments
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

/-! ## Translation -/

theorem Nice.sub_const (h : Nice f g R) {a : ℂ} (ha : a ∈ KZ.Qbar) :
    Nice (fun x => f x - a) g (R + ‖a‖) where
  sa_f := by
    have h1 := h.sa_f
    have h2 := sa_qbar (X := Fin N → ℝ) ha
    sadef
  sa_g := h.sa_g
  bd := fun x => (norm_sub_le _ _).trans (by gcongr; exact h.bd x)
  int_g := h.int_g

theorem Phi_sub_const (a s : ℂ) :
    Phi volume (fun x => f x - a) g s = Phi volume f g (s + a) := by
  simp only [Phi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  congr 2; ring

/-- A value taken on a set of positive measure is algebraic. -/
theorem mass_eq_zero (h : Nice f g R) {a : ℂ} (ha : a ∉ KZ.Qbar) : ∫ x in f ⁻¹' {a}, g x = 0 := by
  refine setIntegral_measure_zero _ ?_
  by_contra hne
  have hs : Geo.SA {a.re, a.im} (fun x => x ∈ f ⁻¹' {a}) := by
    have h1 := h.sa_f.mono (empty_subset {a.re, a.im})
    have h2 : Geo.SA {a.re, a.im} (fun _ : Fin N → ℝ => a.re) := Geo.SA.of_mem (by simp)
    have h3 : Geo.SA {a.re, a.im} (fun _ : Fin N → ℝ => a.im) := Geo.SA.of_mem (by simp)
    simp only [mem_preimage, mem_singleton_iff, Complex.ext_iff]
    sadef
  have hint : (interior (f ⁻¹' {a})).Nonempty := by
    by_contra h4
    rw [not_nonempty_iff_eq_empty] at h4
    exact hne (hs.qf.volume_zero_of_interior_empty (Subring.subtype_injective _) h4)
  obtain ⟨x, hx, hx'⟩ := (Geo.SA.dense_const ∅ (Fin N → ℝ)).inter_open_nonempty _
    isOpen_interior hint
  have h1 : f x = a := (interior_subset hx : x ∈ f ⁻¹' {a})
  have h2 : Geo.SA.Const ∅ (f x) := h.sa_f.comp hx'
  rw [h1] at h2
  exact ha (mem_algebraicClosure_iff.mpr (Geo.SA.const_complex_empty_iff.mp h2))

/-- Principal parts at an algebraic point `a`. -/
theorem principal_parts_at (hn : Nice f g R) {r : ℂ → ℂ} {Z : Set ℂ} (hZ : Z.Finite)
    (hr : ∀ s ∉ Z, DifferentiableAt ℂ r s) {R₂ : ℝ}
    (hfar : ∀ s, R₂ < ‖s‖ → Phi volume f g s = r s) {a : ℂ} (ha : a ∈ KZ.Qbar) {n : ℕ}
    {c : ℕ → ℂ} {h : ℂ → ℂ} (hh : ContinuousAt h a)
    (hp : ∀ᶠ s in 𝓝[≠] a, r s = (∑ j ∈ Finset.range n, c j * (s - a)⁻¹ ^ (j + 1)) + h s)
    (hc : ∀ j, n ≤ j → c j = 0) :
    piP (c 0 - ∫ x in f ⁻¹' {a}, g x) ∧ ∀ j, 1 ≤ j → piP (c j) := by
  have hb : ∀ᶠ s in 𝓝[≠] a, ‖h s‖ ≤ ‖h a‖ + 1 := by
    have := (hh.norm.eventually (gt_mem_nhds (lt_add_one ‖h a‖)))
    exact (this.mono fun s hs => le_of_lt hs).filter_mono nhdsWithin_le_nhds
  have h1 := hp.and hb
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, hδ'⟩ := h1
  have := principal_parts (hn.sub_const ha) (r := fun s => r (s + a))
    (Z := (fun s => s + a) ⁻¹' Z) (hZ.preimage (add_left_injective a).injOn)
    (fun s hs => (hr (s + a) hs).comp s (by fun_prop)) (R₂ := R₂ + ‖a‖) (fun s hs => by
      rw [Phi_sub_const]
      refine hfar _ ?_
      have := norm_sub_le (s + a) a
      rw [add_sub_cancel_right] at this
      linarith) (n := n) (c := c) hδ (C := ‖h a‖ + 1) (fun s h0 h2 => by
      have h3 := hδ' (y := s + a) (by rw [dist_eq_norm, add_sub_cancel_right]; exact h2)
        (by simpa using norm_pos_iff.1 h0)
      rw [h3.1, add_sub_cancel_right, add_sub_cancel_left]; exact h3.2) hc
  have h2 : (fun x => f x - a) ⁻¹' {0} = f ⁻¹' {a} := by ext x; simp [sub_eq_zero]
  rwa [h2] at this

/-! ## Vanishing moments -/

theorem Phi_eq_sum (hn : Nice f g R) {m₀ : ℕ} (hm : ∀ m ≥ m₀, mom f g m = 0) {s : ℂ}
    (hs : R < ‖s‖) :
    Phi volume f g s = ∑ m ∈ Finset.range m₀, mom f g m * s⁻¹ ^ (m + 1) := by
  have h1 := hasSum_Phi hn.meas_f hn.bd hn.int_g hs
  refine h1.unique (hasSum_sum_of_ne_finset_zero fun m hm' => ?_)
  have : mom f g m = 0 := hm m (by simpa using hm')
  simp only [mom] at this
  rw [this, zero_mul]

/-- **Theorem 1.2** for nice pairs. -/
theorem mass_nice (hn : Nice f g R) {m₀ : ℕ} (hm : ∀ m ≥ m₀, mom f g m = 0) :
    piP (∫ x in f ⁻¹' {0}ᶜ, g x) ∧ (∀ a ≠ 0, piP (∫ x in f ⁻¹' {a}, g x)) ∧
      ∀ j ≥ 1, piP (mom f g j) := by
  let r : ℂ → ℂ := fun s => ∑ m ∈ Finset.range m₀, mom f g m * s⁻¹ ^ (m + 1)
  have hr : ∀ s ∉ ({0} : Set ℂ), DifferentiableAt ℂ r s := by
    intro s hs
    have hs : s ≠ 0 := hs
    exact DifferentiableAt.fun_sum fun m _ => ((differentiableAt_inv hs).pow _).const_mul _
  have h0 := principal_parts_at hn (finite_singleton 0) hr (fun s hs => Phi_eq_sum hn hm hs)
    (zero_mem KZ.Qbar) (n := m₀) (c := mom f g) (h := fun _ => 0) continuousAt_const
    (Eventually.of_forall fun s => by simp [r]) hm
  refine ⟨?_, fun a ha => ?_, h0.2⟩
  · have h1 := integral_add_compl (hn.meas_f (measurableSet_singleton (0 : ℂ))) hn.int_g
    have h2 : mom f g 0 = ∫ x, g x := by simp [mom]
    rw [← preimage_compl] at h1
    have h3 : ∫ x in f ⁻¹' {0}ᶜ, g x = mom f g 0 - ∫ x in f ⁻¹' {0}, g x := by
      rw [h2, ← h1]; ring
    rw [h3]; exact h0.1
  · by_cases haQ : a ∈ KZ.Qbar
    · have h1 := (principal_parts_at hn (finite_singleton 0) hr (fun s hs => Phi_eq_sum hn hm hs)
        haQ (n := 0) (c := fun _ => 0) (h := r) (hr a ha).continuousAt
        (Eventually.of_forall fun s => by simp) (fun _ _ => rfl)).1
      simpa using piP_neg h1
    · rw [mass_eq_zero hn haQ]; exact piP_zero

/-! ## Continuation at a non-exceptional point -/

/-- A cone through `p` missing a finite set. -/
theorem exists_cone_through {E : Set ℂ} (hE : E.Finite) {p : ℂ} (hp : p ∉ E) :
    ∃ (a ω : ℂ) (k : ℕ), a ∈ KZ.Qbar ∧ ω ∈ KZ.Qbar ∧ ω ≠ 0 ∧ 2 ≤ k ∧
      p ∈ reg a ω 0 (-ang k) (ang k) ∧ ∀ s ∈ cReg a ω 0 (-ang k) (ang k), s ∉ E := by
  -- direction
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ e ∈ E, ∀ t : ℝ, 0 ≤ t → e ≠ p + t * (1 + n * Complex.I) := by
    by_contra hcon
    push Not at hcon
    choose e he t ht hte using hcon
    have hinj : Function.Injective e := by
      intro n m hnm
      have h1 := hte n
      rw [hnm, hte m] at h1
      have h2 := add_left_cancel h1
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
  set v : ℂ := 1 + n * Complex.I with hv
  have hv0 : v ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hv] at this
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
      (Real.cos (ang k) * ‖q.1 * (p - q.2)‖ < (q.1 * (p - q.2)).re ∧ q.1 ≠ 0) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · rw [Filter.eventually_all_finite hE]
      intro e he
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (hkE e he)
    · refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      have : v⁻¹ * (p - a₀) = (η : ℂ) := by
        rw [ha₀, sub_sub_cancel]; field_simp
      simp only [this, Complex.norm_real, Real.norm_of_nonneg hη0.le, Complex.ofReal_re]
      nlinarith [cos_ang_lt_one k]
    · exact (continuousAt_fst.eventually_ne (by simpa using hv0))
  obtain ⟨⟨ω, a⟩, hωa, hq⟩ := (dense_Qbar.prod dense_Qbar).inter_nhds_nonempty e3
  obtain ⟨hqE, hqp, hω0⟩ := hq
  have hk0 := ang_pos k
  have hkπ : ang k ≤ Real.pi := by linarith [ang_le hk, Real.pi_pos]
  have hm0 : ∀ t : ℂ, mob 0 t = t := fun t => by simp [mob]
  refine ⟨a, ω, k, hωa.2, hωa.1, hω0, hk, ?_, fun s hs hsE => ?_⟩
  · change mob 0 (ω * (p - a)) ∈ openCone _ _
    rw [hm0, mem_openCone_symm hk0.le hkπ]; exact hqp
  · have hs' : mob 0 (ω * (s - a)) ∈ closedCone (-ang k) (ang k) := hs
    rw [hm0, mem_closedCone_symm hk0.le hkπ] at hs'
    exact absurd hs'.2 (not_le.2 (hqE s hsE))

/-- If `q Φ = p` near `∞`, then `p` vanishes at every zero of `q` outside `E ⊂ ℚ̄`. -/
theorem poles_nice (hn : Nice f g R) {p q : Polynomial ℂ} {R₂ : ℝ}
    (hfar : ∀ s, R₂ < ‖s‖ → q.eval s * Phi volume f g s = p.eval s) {a : ℂ} (hq : q.eval a = 0)
    (ha : a ∉ KZ.Qbar) : p.eval a = 0 := by
  obtain ⟨E, R', hRR, hE, hEQ, hR'0, hth⟩ := thimbleThm N f g R hn
  obtain ⟨b, ω, k, hb, hω, hω0, hk, hmem, hmiss⟩ := exists_cone_through hE fun h => ha (hEQ h)
  have hk0 := ang_pos k
  have hkπ : ang k ≤ Real.pi := by linarith [ang_le hk, Real.pi_pos]
  obtain ⟨M, F, G, R₁, e, hF, hG, hloc, he, hefar, hid⟩ := thimble_data hn hkπ
    (hth b ω 0 hb hω hω0 (zero_mem KZ.Qbar) (by simp) _ _ (goodAngles_ang hk) hmiss)
  set V := reg b ω 0 (-ang k) (ang k) with hV
  have hVo : IsOpen V := isOpen_reg b ω 0 hkπ
  have hm0 : ∀ t : ℂ, mob 0 t = t := fun t => by simp [mob]
  set T := max (max (max R R₁) R₂) 0 + 1 + ‖b‖ with hT
  have hT0 : 0 < T := by
    have := le_max_right (max (max R R₁) R₂) 0
    have := norm_nonneg b
    linarith
  let z₀ : ℂ := b + ω⁻¹ * (T * ‖ω‖ : ℝ)
  have hω1 : 0 < ‖ω‖ := norm_pos_iff.2 hω0
  have hz₀V : z₀ ∈ V := by
    change mob 0 (ω * (z₀ - b)) ∈ openCone _ _
    rw [hm0, add_sub_cancel_left, mul_inv_cancel_left₀ hω0, mem_openCone_symm hk0.le hkπ,
      Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
    have : 0 < T * ‖ω‖ := by positivity
    nlinarith [cos_ang_lt_one k]
  have hz₀n : max (max R R₁) R₂ < ‖z₀‖ := by
    have h1 : ‖ω⁻¹ * ((T * ‖ω‖ : ℝ) : ℂ)‖ = T := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp
    have h2 := norm_sub_le z₀ b
    rw [add_sub_cancel_left, h1] at h2
    have := le_max_left (max (max R R₁) R₂) 0
    linarith
  have hev : (fun s => q.eval s * e s) =ᶠ[𝓝 z₀] fun s => p.eval s := by
    filter_upwards [hVo.mem_nhds hz₀V, (isOpen_lt continuous_const continuous_norm).mem_nhds hz₀n]
      with s h1 h2
    have h2 : max (max R R₁) R₂ < ‖s‖ := h2
    have h3 : max R R₁ < ‖s‖ := (le_max_left _ _).trans_lt h2
    have h4 : e s = Phi volume f g s := hefar ⟨h1, (le_max_left _ _).trans_lt h3,
      Or.inl ((le_max_right _ _).trans_lt h3)⟩
    rw [h4, hfar s ((le_max_right _ _).trans_lt h2)]
  have hEq := ((show DifferentiableOn ℂ (fun s => q.eval s * e s) V from
      q.differentiable.differentiableOn.mul he).analyticOnNhd hVo).eqOn_of_preconnected_of_eventuallyEq
    ((show DifferentiableOn ℂ (fun s => p.eval s) V from
      p.differentiable.differentiableOn).analyticOnNhd hVo)
    (isPreconnected_reg hω0 (by linarith) hkπ (by simp)) hz₀V hev
  have := hEq hmem
  simp only [hq, zero_mul] at this
  exact this.symm

/-! ## Principal parts of meromorphic functions -/

/-- `c` is the sequence of coefficients of the principal part of `r` at `a`:
`r(s) = Σ_k c_k (s-a)^{-k-1} + h(s)` near `a`, with `h` analytic at `a`, the sum being finite. -/
def IsPrincipalPart (r : ℂ → ℂ) (a : ℂ) (c : ℕ → ℂ) : Prop :=
  ∃ n, (∀ k, n ≤ k → c k = 0) ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧
    ∀ᶠ s in 𝓝[≠] a, r s = (∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ (k + 1)) + h s

theorem taylor_step {F : ℂ → ℂ} {a : ℂ} (hF : AnalyticAt ℂ F a) (n : ℕ) :
    ∃ (t : ℕ → ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h a ∧
      ∀ s, F s = (∑ i ∈ Finset.range n, t i * (s - a) ^ i) + (s - a) ^ n * h s := by
  induction n with
  | zero => exact ⟨fun _ => 0, F, hF, fun s => by simp⟩
  | succ n ih =>
    obtain ⟨t, h, hh, hs⟩ := ih
    obtain ⟨p, hp⟩ := hh
    refine ⟨fun i => if i = n then h a else t i, dslope h a, ⟨_, hp.has_fpower_series_dslope_fslope⟩,
      fun s => ?_⟩
    rw [Finset.sum_range_succ, hs s]
    have h1 : ∑ i ∈ Finset.range n, (if i = n then h a else t i) * (s - a) ^ i =
        ∑ i ∈ Finset.range n, t i * (s - a) ^ i :=
      Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_right (Finset.mem_range.1 hi).ne]
    have h2 := sub_smul_dslope h a s
    rw [smul_eq_mul] at h2
    simp only [h1, ite_true]
    rw [pow_succ, mul_assoc, h2]; ring

/-- Every meromorphic function has a principal part. -/
theorem exists_isPrincipalPart {r : ℂ → ℂ} {a : ℂ} (hr : MeromorphicAt r a) :
    ∃ c, IsPrincipalPart r a c := by
  obtain ⟨n, hn⟩ := hr
  obtain ⟨t, h, hh, hs⟩ := taylor_step hn n
  refine ⟨fun k => if k < n then t (n - 1 - k) else 0, n, fun k hk => ite_eq_right (by omega), h, hh, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hsa
  have h0 : s - a ≠ 0 := sub_ne_zero.2 hsa
  have h1 := hs s
  rw [smul_eq_mul] at h1
  have h2 : r s = (s - a)⁻¹ ^ n * ((s - a) ^ n * r s) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
  rw [h2, h1, mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul,
    Finset.mul_sum, ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rw [ite_eq_left hk]
  have : (s - a)⁻¹ ^ n = (s - a)⁻¹ ^ (k + 1) * (s - a)⁻¹ ^ (n - 1 - k) := by
    rw [← pow_add]; congr 1; omega
  rw [this, inv_pow (s - a) (n - 1 - k)]
  have h3 : (s - a) ^ (n - 1 - k) ≠ 0 := pow_ne_zero _ h0
  field_simp

/-- **Theorem 1.4** for nice pairs. -/
theorem rational_nice (hn : Nice f g R) {r : RatFunc ℂ} {R₂ : ℝ}
    (hfar : ∀ s, R₂ < ‖s‖ → Phi volume f g s = r.eval (RingHom.id ℂ) s) :
    (∀ a, r.denom.eval a = 0 → a ∈ KZ.Qbar) ∧
    ∀ a c, IsPrincipalPart (fun s => r.eval (RingHom.id ℂ) s) a c →
      piP (c 0 - ∫ x in f ⁻¹' {a}, g x) ∧ ∀ k, 1 ≤ k → piP (c k) := by
  have hev : ∀ s, r.eval (RingHom.id ℂ) s = r.num.eval s / r.denom.eval s := fun s => by
    simp [RatFunc.eval, Polynomial.eval₂_id]
  have hd0 : r.denom ≠ 0 := r.denom_ne_zero
  have hZ : {s | r.denom.eval s = 0}.Finite := by
    simpa using Polynomial.finite_setOfPred_isRoot hd0
  have hr : ∀ s ∉ {s | r.denom.eval s = 0},
      DifferentiableAt ℂ (fun s => r.eval (RingHom.id ℂ) s) s := by
    intro s hs
    simp only [hev]
    exact (r.num.differentiable s).div (r.denom.differentiable s) hs
  obtain ⟨R₃, hR₃⟩ : ∃ R₃, ∀ s, r.denom.eval s = 0 → ‖s‖ ≤ R₃ := by
    obtain ⟨C, hC⟩ := hZ.isBounded.exists_norm_le; exact ⟨C, hC⟩
  have hpoles : ∀ a, r.denom.eval a = 0 → a ∈ KZ.Qbar := by
    intro a ha
    by_contra haQ
    have h1 := poles_nice hn (p := r.num) (q := r.denom) (R₂ := max R₂ R₃) (fun s hs => by
      rw [hfar s ((le_max_left _ _).trans_lt hs), hev, mul_div_cancel₀]
      intro h0
      exact absurd (hR₃ s h0) (not_le.2 ((le_max_right _ _).trans_lt hs))) ha haQ
    obtain ⟨u, v, huv⟩ := r.isCoprime_num_denom
    have := congrArg (Polynomial.eval a) huv
    simp [h1, ha] at this
  refine ⟨hpoles, fun a c => ?_⟩
  rintro ⟨n, hc, h, hh, hp⟩
  by_cases haQ : a ∈ KZ.Qbar
  · exact principal_parts_at hn hZ hr hfar haQ hh.continuousAt hp hc
  · -- at a non-algebraic point `r` is analytic and all coefficients vanish
    have hda := (hr a fun h => haQ (hpoles a h)).continuousAt
    have hall : ∀ k, c k = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨k, hk⟩ := hcon
      have hex : ∃ m, ∀ k, m ≤ k → c k = 0 := ⟨n, hc⟩
      classical
      set m := Nat.find hex with hm
      have hm1 := Nat.find_spec hex
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · exact absurd (hm1 k (by rw [← hm, h0]; exact Nat.zero_le _)) hk
        · exact h0
      have hm2 : c (m - 1) ≠ 0 := by
        have := Nat.find_min hex (m := m - 1) (by omega)
        push Not at this
        obtain ⟨j, hj, hj'⟩ := this
        have : j = m - 1 := by
          by_contra h0
          exact hj' (hm1 j (by omega))
        rwa [this] at hj'
      have hmn : m ≤ n := Nat.find_min' hex hc
      -- multiply by `(s-a)^m` and let `s → a`
      have l1 : Tendsto (fun s => (s - a) ^ m * (r.eval (RingHom.id ℂ) s - h s)) (𝓝[≠] a)
          (𝓝 0) := by
        have : ContinuousAt (fun s => (s - a) ^ m * (r.eval (RingHom.id ℂ) s - h s)) a :=
          (by fun_prop : ContinuousAt (fun s : ℂ => (s - a) ^ m) a).mul (hda.sub hh.continuousAt)
        have h2 := this.tendsto
        simp only [sub_self, zero_pow hm0.ne', zero_mul] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have l2 : Tendsto (fun s => ∑ k ∈ Finset.range m, c k * (s - a) ^ (m - 1 - k)) (𝓝[≠] a)
          (𝓝 (c (m - 1))) := by
        have : ContinuousAt (fun s => ∑ k ∈ Finset.range m, c k * (s - a) ^ (m - 1 - k)) a := by
          fun_prop
        have h2 := this.tendsto
        have h3 : ∑ k ∈ Finset.range m, c k * (a - a) ^ (m - 1 - k) = c (m - 1) := by
          rw [Finset.sum_eq_single (m - 1)]
          · simp
          · intro b hb hb'
            have := Finset.mem_range.1 hb
            rw [sub_self, zero_pow (by omega), mul_zero]
          · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
        simp only [h3] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      refine hm2 (tendsto_nhds_unique (l2.congr' ?_) l1)
      filter_upwards [hp, self_mem_nhdsWithin] with s hs hsa
      have h0 : s - a ≠ 0 := sub_ne_zero.2 hsa
      rw [hs, add_sub_cancel_right, Finset.mul_sum]
      have e1 : ∑ k ∈ Finset.range n, (s - a) ^ m * (c k * (s - a)⁻¹ ^ (k + 1)) =
          ∑ k ∈ Finset.range m, (s - a) ^ m * (c k * (s - a)⁻¹ ^ (k + 1)) := by
        refine (Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_).symm
        rw [hm1 i (not_lt.1 fun h => hi (Finset.mem_range.2 h))]; ring
      rw [e1]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      have : (s - a) ^ m = (s - a) ^ (m - 1 - k) * (s - a) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [this, inv_pow]; field_simp
    rw [mass_eq_zero hn haQ]
    simp only [hall, sub_zero]
    exact ⟨piP_zero, fun _ _ => piP_zero⟩

end SemialgMoments

end
