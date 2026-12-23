module

public import SemialgMoments.Jump
public import SemialgMoments.K.Base
public import SemialgMoments.K.Rational
public import SemialgMoments.K.PairThms

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`SemialgMoments.Jump`. -/

open MeasureTheory Metric Set Filter Topology
open_orig Problem26 Problem26.LayerA Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

namespace SemialgMoments.K

theorem sum_two {M M' : ℕ} {F G : (Fin M → ℝ) → ℂ} {F' G' : (Fin M' → ℝ) → ℂ}
    (hF : Geo.SA kk F) (hG : Geo.SA kk G) (hF' : Geo.SA kk F') (hG' : Geo.SA kk G') :
    ∃ (K : ℕ) (A B : (Fin K → ℝ) → ℂ), Geo.SA kk A ∧ Geo.SA kk B ∧
      ∀ Φ : ℂ → ℂ, Integrable (fun x => Φ (F x) * G x) → Integrable (fun x => Φ (F' x) * G' x) →
        Integrable (fun u => Φ (A u) * B u) ∧
          ∫ u, Φ (A u) * B u = (∫ x, Φ (F x) * G x) + ∫ x, Φ (F' x) * G' x := by
  let N : Fin 2 → ℕ := Fin.cases M fun _ => M'
  let f : ∀ i, (Fin (N i) → ℝ) → ℂ := Fin.cases F fun _ => F'
  let g : ∀ i, (Fin (N i) → ℝ) → ℂ := Fin.cases G fun _ => G'
  obtain ⟨K, A, B, hA, hB, h, -⟩ := sumFam N f g (Fin.cases hF fun _ => hF')
    (Fin.cases hG fun _ => hG')
  refine ⟨K, A, B, hA, hB, fun Φ h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := h Φ (Fin.cases h1 fun _ => h2)
  exact ⟨h3, h4.trans (Fin.sum_univ_two _)⟩

theorem jump_core {M : ℕ} {F G : (Fin M → ℝ) → ℂ} (hF : Geo.SA kk F) (hG : Geo.SA kk G)
    (hG1 : IntegrableOn G (F ⁻¹' closedBall 0 1)) {J : ℂ → ℂ} (hJ : DifferentiableOn ℂ J (ball 0 2))
    (hid : ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 2 →
      (Real.pi : ℂ) * ∫ u, φ (F u) * G u = ∫ s, φ s * J s) : piP KR (J 0) := by
  have hπ0 := Real.pi_pos
  set α₁ := ang 3 with hα₁
  set α₂ := ang 2 with hα₂
  have e1 : α₁ = α₂ / 2 := ang_succ 2
  have e2 : 0 < α₂ := ang_pos 2
  have e3 : α₂ ≤ Real.pi / 4 := ang_le le_rfl
  have hαQ₁ : Complex.exp (α₁ * Complex.I) ∈ Qb := exp_ang_mem _
  have hαQ₂ : Complex.exp (α₂ * Complex.I) ∈ Qb := exp_ang_mem _
  set S := sector 1 α₁ α₂ with hS
  have hSo : IsOpen S := isOpen_sector (by linarith)
  have hSm := hSo.measurableSet
  have hSsa : Geo.SA kk (fun s : ℂ => s ∈ S) :=
    sa_sector (by linarith) (by linarith) (by linarith) hαQ₁ hαQ₂
  have hSb : S ⊆ closedBall 0 1 := sector_subset_ball.trans ball_subset_closedBall
  have hS2 : S ⊆ ball 0 2 := hSb.trans (closedBall_subset_ball (by norm_num))
  have hFm := measurable_of_sa hF
  have hGm := measurable_of_sa hG
  let h : ℂ → ℂ := dslope J 0
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have hhc : ContinuousOn h (ball 0 2) :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0m)).2 hJ).continuousOn
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hhc.mono (closedBall_subset_ball (by norm_num)))
  have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 (mem_closedBall_self zero_le_one))
  have hhb : ∀ s ∈ S, ‖h s‖ ≤ C₀ := fun s hs => hC₀ s (hSb hs)
  have hhi : ∀ w : ℝ, 0 < w → IntegrableOn (fun s => kw w s * h s) S := fun w hw =>
    integrableOn_kw_bounded hw ((hhc.mono hS2).aestronglyMeasurable hSm) hhb
  have hki : ∀ w : ℝ, 0 < w → IntegrableOn (fun s => kw w s * s⁻¹) S := fun w hw => by
    simpa using integrableOn_kw_pow (γ₁ := α₁) (γ₂ := α₂) (j := 0) (w := w) (by simpa using hw)
  have hJd : ∀ w : ℝ, ∀ s ∈ S, kw w s * s⁻¹ * J s = J 0 * (kw w s * s⁻¹) + kw w s * h s := by
    intro w s hs
    have hs0 := ne_zero_of_mem_sector hs
    have h1 := sub_smul_dslope J 0 s
    rw [sub_zero, smul_eq_mul] at h1
    have h2 : J s = J 0 + s * h s := by rw [h1]; ring
    rw [h2]; field_simp
  have hWn : ∀ w, 2 ≤ w → ∀ s ∈ S, ‖kw w s * s⁻¹‖ ≤ 1 := by
    intro w hw s hs
    have hs0 := ne_zero_of_mem_sector hs
    rw [norm_mul, norm_kw hs0, norm_inv, ← Real.rpow_neg_one, ← Real.rpow_add (norm_pos_iff.2 hs0)]
    exact Real.rpow_le_one (norm_nonneg _) hs.2.1.le (by linarith)
  have hGS : IntegrableOn G (F ⁻¹' S) := hG1.mono_set (preimage_mono hSb)
  have hGi : ∀ w, 2 ≤ w → IntegrableOn (fun u => kw w (F u) * (F u)⁻¹ * G u) (F ⁻¹' S) := by
    intro w hw
    refine Integrable.mono' (Integrable.norm hGS)
      ((((measurable_kw w).comp hFm).mul hFm.inv).mul hGm).aestronglyMeasurable
      ((ae_restrict_iff' (hFm hSm)).2 (ae_of_all _ fun u hu => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hWn w hw _ hu)
  classical
  let t : (Fin M → ℝ) → ℝ := fun u => if F u ∈ S then ‖F u‖ else 0
  let g' : (Fin M → ℝ) → ℂ := fun u =>
    if F u ∈ S then ((starRingEnd ℂ (F u)) ^ 2)⁻¹ * G u else 0
  have hSF : Geo.SA kk (fun u => F u ∈ S) := hSsa.comp hF
  have ht : Geo.SA kk t := by simp only [t]; sadef
  have hg' : Geo.SA kk g' := by simp only [g']; sadef
  have hkw : ∀ w : ℝ, ∀ s : ℂ, s ≠ 0 →
      kw w s * s⁻¹ = ((‖s‖ ^ w : ℝ) : ℂ) * ((starRingEnd ℂ s) ^ 2)⁻¹ := by
    intro w s hs
    rw [kw, mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hs, one_div]
  have hI0 : ∀ w, 0 < w → ∫ u, ((t u ^ w : ℝ) : ℂ) * g' u =
      ∫ u in F ⁻¹' S, kw w (F u) * (F u)⁻¹ * G u := by
    intro w hw'
    rw [← integral_indicator (hFm hSm)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [t, g', indicator, mem_preimage]
    split_ifs with hu
    · rw [hkw w _ (ne_zero_of_mem_sector hu)]; ring
    · simp
  have hrep := zRep M t g' 1 2 ht hg' (fun u => by
      simp only [t]; split_ifs with hu
      · exact ⟨norm_nonneg _, hu.2.1.le⟩
      · simp) two_pos (by
      have h1 := Integrable.norm (hGi 2 le_rfl)
      rw [← IntegrableOn, ← integrable_indicator_iff (hFm hSm)] at h1
      refine h1.congr (ae_of_all _ fun u => ?_)
      simp only [t, g', indicator, mem_preimage]
      split_ifs with hu
      · rw [hkw 2 _ (ne_zero_of_mem_sector hu), mul_assoc, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      · simp)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hkv : ∀ w : ℝ, 0 < w → ∫ s in S, kw w s * s⁻¹ = angC α₁ α₂ 0 / w := fun w hw => by
    have := integral_kw_pow (γ₁ := α₁) (γ₂ := α₂) (j := 0) (w := w) (by linarith) (by linarith)
      (by linarith) (by simpa using hw)
    simpa using this
  let A : ℝ → ℂ := fun w => (Real.pi : ℂ)⁻¹ * (J 0 * angC α₁ α₂ 0 * (w : ℂ)⁻¹ +
    ∫ s in S, kw w s * h s)
  have hA : AnalyticOnNhd ℝ A (Ioi 0) := by
    have a1 : AnalyticOnNhd ℝ (fun w : ℝ => J 0 * angC α₁ α₂ 0 * (w : ℂ)⁻¹) (Ioi 0) := by
      intro w hw
      exact analyticAt_const.mul ((analyticAt_ofReal w).inv (by
        have : (0 : ℝ) < w := hw
        exact_mod_cast this.ne'))
    exact analyticOnNhd_const.mul (a1.add (analytic_mellin hhi))
  have hAI : ∀ w, 2 ≤ w → A w = ∫ u, ((t u ^ w : ℝ) : ℂ) * g' u := by
    intro w hw
    have hw0 : 0 < w := by linarith
    have h1 := weighted_identity' (P := fun _ => 0) (e := J) (W := fun s => kw w s * s⁻¹) hSo
      isBounded_sector hFm (fun φ h1 h2 h3 => by simpa using hid φ h1 h2 (h3.trans hS2))
      (fun s hs => ((continuousAt_kw (ne_zero_of_mem_sector hs)).mul
        (continuousAt_inv₀ (ne_zero_of_mem_sector hs))).continuousWithinAt)
      (by simp) (hGi w hw) (by
        refine IntegrableOn.congr_fun (((hki w hw0).const_mul (J 0)).add (hhi w hw0))
          (fun s hs => (hJd w s hs).symm) hSm)
    rw [setIntegral_congr_fun hSm (hJd w), integral_add ((hki w hw0).const_mul _) (hhi w hw0),
      integral_const_mul, hkv w hw0] at h1
    simp only [mul_zero, integral_zero, zero_add] at h1
    rw [hI0 w hw0]
    simp only [A]
    rw [inv_mul_eq_iff_eq_mul₀ hπ, h1]; ring
  have hlim : Tendsto (fun w : ℝ => (w : ℂ) * A w) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ)⁻¹ * (J 0 * angC α₁ α₂ 0 + 0))) := by
    have l1 : Tendsto (fun w : ℝ => J 0 * angC α₁ α₂ 0 * ((w : ℂ) * (w : ℂ)⁻¹)) (𝓝[>] 0)
        (𝓝 (J 0 * angC α₁ α₂ 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have : (0 : ℝ) < w := hw
      rw [mul_inv_cancel₀ (by exact_mod_cast this.ne'), mul_one]
    have l2 := tendsto_mellin_bounded (γ₁ := α₁) (γ₂ := α₂) (h := h) hC0 hhb
    refine ((l1.add l2).const_mul (Real.pi : ℂ)⁻¹).congr fun w => ?_
    simp only [A]; ring
  have hL := hrep.mem_of_tendsto two_pos hA hAI hlim
  have hs0 : angC α₁ α₂ 0 ≠ 0 := by
    rw [angC_zero]; exact Route.sectorConst_ne_zero (by linarith) (by linarith)
  have hsQ : (angC α₁ α₂ 0)⁻¹ ∈ (periodRing KR) := by
    rw [angC_zero]; exact qbar_mem_periodRing (inv_mem (sectorConst_mem_Qb hαQ₁ hαQ₂))
  refine ⟨_, mul_mem hsQ hL, ?_⟩
  field_simp
  ring

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-- A continuation `e` of the germ to the connected open set `V`, with its thimble current. -/
structure IsCont (f g : (Fin N → ℝ) → ℂ) (V : Set ℂ) (e : ℂ → ℂ) : Prop where
  op : IsOpen V
  conn : IsPreconnected V
  diff : DifferentiableOn ℂ e V
  far : ∀ T : ℝ, ∃ z₀ ∈ V, T < ‖z₀‖ ∧ e =ᶠ[𝓝 z₀] Phi volume f g
  cur : ∃ (M : ℕ) (F G : (Fin M → ℝ) → ℂ), Geo.SA kk F ∧ Geo.SA kk G ∧
    (∀ K, IsCompact K → K ⊆ V → IntegrableOn G (F ⁻¹' K)) ∧
    ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ s, φ s * Phi volume f g s) + (Real.pi : ℂ) * ∫ u, φ (F u) * G u = ∫ s, φ s * e s

/-- Outside a finite set of algebraic numbers, every point lies in the domain of a continuation. -/
theorem exists_isCont (hn : Nice f g R) : ∃ E : Set ℂ, E.Finite ∧ E ⊆ (Qb : Set ℂ) ∧
    ∀ z ∉ E, ∃ V e, z ∈ V ∧ IsCont f g V e := by
  obtain ⟨E, R', hRR, hE, hEQ, hR'0, hth⟩ := thimbleThm N f g R hn
  refine ⟨E, hE, hEQ, fun z hz => ?_⟩
  obtain ⟨b, ω, k, hb, hω, hω0, hk, hmem, hmiss⟩ := exists_cone_through hE hz
  have hk0 := ang_pos k
  have hkπ : ang k ≤ Real.pi := by linarith [ang_le hk, Real.pi_pos]
  obtain ⟨M, F, G, R₁, e, hF, hG, hloc, he, hefar, hid⟩ := thimble_data hn hkπ
    (hth b ω 0 hb hω hω0 (zero_mem Qb) (by simp) _ _ (goodAngles_ang hk) hmiss)
  have hm0 : ∀ t : ℂ, mob 0 t = t := fun t => by simp [mob]
  have hVo := isOpen_reg b ω 0 (γ₁ := -ang k) hkπ
  refine ⟨_, e, hmem, ⟨hVo, isPreconnected_reg hω0 (by linarith) hkπ (by simp), he, fun T' => ?_,
    ⟨M, F, G, hF, hG, hloc, hid⟩⟩⟩
  set T := max (max (max R R₁) T') 0 + 1 + ‖b‖ with hT
  have hT0 : 0 < T := by
    have := le_max_right (max (max R R₁) T') 0
    have := norm_nonneg b
    linarith
  let z₀ : ℂ := b + ω⁻¹ * (T * ‖ω‖ : ℝ)
  have hω1 : 0 < ‖ω‖ := norm_pos_iff.2 hω0
  have hz₀V : z₀ ∈ reg b ω 0 (-ang k) (ang k) := by
    change mob 0 (ω * (z₀ - b)) ∈ openCone _ _
    rw [hm0, add_sub_cancel_left, mul_inv_cancel_left₀ hω0, mem_openCone_symm hk0.le hkπ,
      Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
    have : 0 < T * ‖ω‖ := by positivity
    nlinarith [cos_ang_lt_one k]
  have hz₀n : max (max R R₁) T' < ‖z₀‖ := by
    have h1 : ‖ω⁻¹ * ((T * ‖ω‖ : ℝ) : ℂ)‖ = T := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp
    have h2 := norm_sub_le z₀ b
    rw [add_sub_cancel_left, h1] at h2
    have := le_max_left (max (max R R₁) T') 0
    linarith
  refine ⟨z₀, hz₀V, (le_max_right _ _).trans_lt hz₀n, ?_⟩
  filter_upwards [hVo.mem_nhds hz₀V, (isOpen_lt continuous_const continuous_norm).mem_nhds hz₀n]
    with s h1 h2
  have h2 : max (max R R₁) T' < ‖s‖ := h2
  have h3 : max R R₁ < ‖s‖ := (le_max_left _ _).trans_lt h2
  exact hefar ⟨h1, (le_max_left _ _).trans_lt h3, Or.inl ((le_max_right _ _).trans_lt h3)⟩

theorem integrable_test {M : ℕ} {F G : (Fin M → ℝ) → ℂ} (hF : Geo.SA kk F) (hG : Geo.SA kk G)
    {V : Set ℂ} (hloc : ∀ K, IsCompact K → K ⊆ V → IntegrableOn G (F ⁻¹' K)) {φ : ℂ → ℂ}
    (hc : Continuous φ) (hs : HasCompactSupport φ) (hV : tsupport φ ⊆ V) :
    Integrable fun u => φ (F u) * G u :=
  integrable_pf (measurable_of_sa hF) (measurable_of_sa hG).aestronglyMeasurable hc hs.isCompact
    (fun z hz => image_eq_zero_of_notMem_tsupport hz) (hloc _ hs.isCompact hV)

/-- **The jump theorem** (paper, Lemma 5.4). -/
theorem jump (hn : Nice f g R) {V V' : Set ℂ} {e e' : ℂ → ℂ} (h : IsCont f g V e)
    (h' : IsCont f g V' e') {a : ℂ} (ha : a ∈ Qb) (haV : a ∈ V) (haV' : a ∈ V') :
    piP KR (e a - e' a) := by
  obtain ⟨M, F, G, hF, hG, hloc, hid⟩ := h.cur
  obtain ⟨M', F', G', hF', hG', hloc', hid'⟩ := h'.cur
  have hVV := h.op.inter h'.op
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hVV a ⟨haV, haV'⟩
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
  set δ : ℂ := ((q : ℝ) : ℂ) with hδ
  have hδQ : δ ∈ Qb := by simpa [hδ] using Qb.algebraMap_mem q
  have hδ0 : δ ≠ 0 := by rw [hδ]; exact_mod_cast hq0.ne'
  have hδn : ‖δ‖ = q := by rw [hδ, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hG'n : Geo.SA kk (fun u => -G' u) := by sadef
  obtain ⟨K, A, B, hA, hB, hAB⟩ := sum_two hF hG hF' hG'n
  let τ : ℂ → ℂ := fun s => δ⁻¹ * (s - a)
  let σ : ℂ → ℂ := fun s => δ * s + a
  have hστ : ∀ s, σ (τ s) = s := fun s => by
    simp only [σ, τ]; rw [mul_inv_cancel_left₀ hδ0]; ring
  have hτσ : ∀ s, τ (σ s) = s := fun s => by
    simp only [σ, τ]; rw [add_sub_cancel_right, inv_mul_cancel_left₀ hδ0]
  have hτc : Continuous τ := by fun_prop
  have hσc : Continuous σ := by fun_prop
  have hσb : ∀ s ∈ ball (0 : ℂ) 2, σ s ∈ V ∩ V' := by
    intro s hs
    refine hb ?_
    rw [mem_ball_zero_iff] at hs
    rw [mem_ball, dist_eq_norm]
    simp only [σ]
    rw [add_sub_cancel_right, norm_mul, hδn]
    nlinarith
  have hAτ : Geo.SA kk (fun u => τ (A u)) := by
    have h1 := sa_qbar (X := Fin K → ℝ) ha
    have h2 := sa_qbar (X := Fin K → ℝ) (inv_mem hδQ)
    simp only [τ]; sadef
  have key := jump_core hAτ hB (J := fun s => δ ^ 2 * (e (σ s) - e' (σ s))) ?_ ?_ ?_
  · have h0 : δ ^ 2 * (e (σ 0) - e' (σ 0)) = δ ^ 2 * (e a - e' a) := by simp [σ]
    rw [h0] at key
    have h1 := piP_mul (qbar_mem_periodRing (inv_mem (pow_mem hδQ 2))) key
    rwa [inv_mul_cancel_left₀ (pow_ne_zero 2 hδ0)] at h1
  · -- local integrability, by testing with an indicator
    set Φ : ℂ → ℂ := (τ ⁻¹' closedBall 0 1).indicator fun _ => 1 with hΦ
    have hKc : IsCompact (τ ⁻¹' closedBall 0 1) := by
      have : τ ⁻¹' closedBall 0 1 = σ '' closedBall 0 1 := by
        ext s; constructor
        · intro hs; exact ⟨τ s, hs, hστ s⟩
        · rintro ⟨t, ht, rfl⟩; rw [mem_preimage, hτσ]; exact ht
      rw [this]; exact (isCompact_closedBall _ _).image hσc
    have hKV : τ ⁻¹' closedBall 0 1 ⊆ V ∩ V' := fun s hs => by
      rw [← hστ s]; exact hσb _ (closedBall_subset_ball (by norm_num) hs)
    have hind : ∀ {n : ℕ} (T k : (Fin n → ℝ) → ℂ), (fun x => Φ (T x) * k x) =
        (T ⁻¹' (τ ⁻¹' closedBall 0 1)).indicator k := by
      intro n T k
      ext x
      by_cases hx : T x ∈ τ ⁻¹' closedBall 0 1
      · rw [hΦ, indicator_of_mem hx, indicator_of_mem (show x ∈ T ⁻¹' (τ ⁻¹' closedBall 0 1) from hx), one_mul]
      · rw [hΦ, indicator_of_notMem hx, indicator_of_notMem (show x ∉ T ⁻¹' (τ ⁻¹' closedBall 0 1) from hx), zero_mul]
    have hm := hKc.isClosed.measurableSet
    have h1 := (hAB Φ (by
      rw [hind, integrable_indicator_iff (measurable_of_sa hF hm)]
      exact hloc _ hKc (hKV.trans inter_subset_left)) (by
      rw [hind, integrable_indicator_iff (measurable_of_sa hF' hm)]
      exact (hloc' _ hKc (hKV.trans inter_subset_right)).neg)).1
    rwa [hind, integrable_indicator_iff (measurable_of_sa hA hm)] at h1
  · intro s hs
    have h1 := hσb s hs
    have h2 : DifferentiableAt ℂ σ s := by fun_prop
    refine (DifferentiableAt.const_mul ?_ _).differentiableWithinAt
    exact (((h.diff _ h1.1).differentiableAt (h.op.mem_nhds h1.1)).comp s h2).sub
      (((h'.diff _ h1.2).differentiableAt (h'.op.mem_nhds h1.2)).comp s h2)
  · intro φ hφc hφs hφt
    let ψ : ℂ → ℂ := fun s => φ (τ s)
    have hψc : Continuous ψ := hφc.comp hτc
    have hts : tsupport ψ ⊆ τ ⁻¹' tsupport φ := closure_minimal
      (fun s hs => subset_tsupport φ hs) ((isClosed_tsupport φ).preimage hτc)
    have hψV : tsupport ψ ⊆ V ∩ V' := fun s hs => by
      rw [← hστ s]; exact hσb _ (hφt (hts hs))
    have hψs : HasCompactSupport ψ := by
      refine (hφs.isCompact.image hσc).of_isClosed_subset (isClosed_tsupport ψ) ?_
      intro s hs; exact ⟨τ s, hts hs, hστ s⟩
    have i1 := integrable_test hF hG hloc hψc hψs (hψV.trans inter_subset_left)
    have i2 := integrable_test hF' hG' hloc' hψc hψs (hψV.trans inter_subset_right)
    have i3 : Integrable fun u => ψ (F' u) * -G' u := by simpa using i2.neg
    have h1 := (hAB ψ i1 i3).2
    have h2 := hid ψ hψc hψs (hψV.trans inter_subset_left)
    have h3 := hid' ψ hψc hψs (hψV.trans inter_subset_right)
    change (Real.pi : ℂ) * ∫ u, ψ (A u) * B u = _
    have h4 : ∫ u, ψ (F' u) * -G' u = -∫ u, ψ (F' u) * G' u := by
      rw [← integral_neg]; simp
    rw [h1, h4]
    have hm : ∀ {V : Set ℂ} {e : ℂ → ℂ}, IsOpen V → ContinuousOn e V → tsupport ψ ⊆ V →
        Integrable fun s => ψ s * e s := by
      intro V e hV he ht
      have h5 : IntegrableOn (fun s => ψ s * e s) (tsupport ψ) :=
        (hψc.continuousOn.mul (he.mono ht)).integrableOn_compact hψs.isCompact
      refine (integrableOn_iff_integrable_of_support_subset fun s hs => ?_).1 h5
      exact subset_tsupport ψ fun h0 => hs (by simp only [h0, zero_mul])
    have je := hm h.op h.diff.continuousOn (hψV.trans inter_subset_left)
    have je' := hm h'.op h'.diff.continuousOn (hψV.trans inter_subset_right)
    have h5 : ∫ s, φ s * (δ ^ 2 * (e (σ s) - e' (σ s))) =
        (∫ s, ψ s * e s) - ∫ s, ψ s * e' s := by
      rw [← integral_sub je je', ← integral_add_right_eq_self (fun s => ψ s * e s - ψ s * e' s) a]
      have h6 := Measure.integral_comp_smul volume
        (fun s : ℂ => ψ (s + a) * e (s + a) - ψ (s + a) * e' (s + a)) (q : ℝ)
      rw [Complex.finrank_real_complex, abs_of_pos (by positivity), eq_inv_smul_iff₀
        (by positivity)] at h6
      rw [← h6, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      have h7 : ((q : ℝ) • s + a) = σ s := by simp only [σ, hδ, Complex.real_smul]
      simp only [ψ]
      rw [h7, hτσ, Complex.real_smul, hδ]
      push_cast; ring
    rw [h5, ← h2, ← h3]; ring

end SemialgMoments.K

end
