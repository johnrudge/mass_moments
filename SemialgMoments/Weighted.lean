module

public import SemialgMoments.Cauchy
public import Problem26.LayerA

/-!
# Weighted forms of the continuation identity

On an open bounded `S`, from `∫ φ P + π ∫ φ(F) G = ∫ φ e` for `φ ∈ C_c(S)`:
* `integrableOn_weighted`: `W e` is integrable on `S` when `W P` and `W(F) G` are;
* `weighted_identity'`: the identity holds for the weight `W`, continuous on `S`.
-/

open MeasureTheory Metric Set Filter Topology Problem26

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section
noncomputable section

namespace SemialgMoments

open LayerA in
theorem continuous_cutoff_mul {S : Set ℂ} (hS : IsOpen S) {W : ℂ → ℂ} (hW : ContinuousOn W S)
    (j : ℕ) : Continuous (fun s => cutoff S j s * W s) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s ∈ tsupport (cutoff S j)
  · exact (continuous_cutoff _ j).continuousAt.mul
      (hW.continuousAt (hS.mem_nhds (tsupport_cutoff_subset' S j hs)))
  · have h0 := (notMem_tsupport_iff_eventuallyEq).1 hs
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [h0] with t ht
    simp [ht]

open LayerA in
theorem cutoff_mul_test {S : Set ℂ} (hS : IsOpen S) (hSb : Bornology.IsBounded S)
    {W : ℂ → ℂ} (hW : ContinuousOn W S) (j : ℕ) :
    HasCompactSupport (fun s => cutoff S j s * W s) ∧
      tsupport (fun s => cutoff S j s * W s) ⊆ S :=
  ⟨HasCompactSupport.mul_right (Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
    (hSb.subset (tsupport_cutoff_subset' S j))),
    (tsupport_mul_subset_left).trans (tsupport_cutoff_subset' S j)⟩

theorem compl_nonempty_of_bounded {S : Set ℂ} (hSb : Bornology.IsBounded S) : Sᶜ.Nonempty := by
  rw [nonempty_compl]
  rintro rfl
  exact NormedSpace.unbounded_univ ℂ ℂ hSb

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} {F G : β → ℂ} {P e : ℂ → ℂ} {S : Set ℂ}

open LayerA in
theorem integrableOn_weighted (hS : IsOpen S) (hSb : Bornology.IsBounded S) (hF : Measurable F)
    (he : ContinuousOn e S)
    (hid : ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ S →
      (∫ s, φ s * P s) + (Real.pi : ℂ) * ∫ u, φ (F u) * G u ∂ν = ∫ s, φ s * e s)
    {W : ℂ → ℝ} (hW : ContinuousOn W S) (hW0 : ∀ s ∈ S, 0 ≤ W s) (hWi : IntegrableOn W S)
    (hP : IntegrableOn (fun s => W s * ‖P s‖) S)
    (hG : IntegrableOn (fun u => W (F u) * ‖G u‖) (F ⁻¹' S) ν) :
    IntegrableOn (fun s => (W s : ℂ) * e s) S := by
  have hSm := hS.measurableSet
  have hFS : MeasurableSet (F ⁻¹' S) := hF hSm
  have hne := compl_nonempty_of_bounded hSb
  -- the phase
  let θ : ℂ → ℂ := fun s => (starRingEnd ℂ) (e s) / ((1 + ‖e s‖ : ℝ) : ℂ)
  have hp : ∀ s, (0 : ℝ) < 1 + ‖e s‖ := fun s => by positivity
  have hθc : ContinuousOn θ S := by
    refine (Complex.continuous_conj.comp_continuousOn he).div
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add he.norm)) fun s _ => ?_
    exact_mod_cast (hp s).ne'
  have hθ1 : ∀ s, ‖θ s‖ ≤ 1 := by
    intro s
    simp only [θ, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hp s)]
    rw [div_le_one (hp s)]; linarith
  let q : ℂ → ℝ := fun s => ‖e s‖ ^ 2 / (1 + ‖e s‖)
  have hθe : ∀ s, θ s * e s = (q s : ℂ) := by
    intro s
    simp only [θ, q]
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hWc : ContinuousOn (fun s => (W s : ℂ) * θ s) S :=
    (Complex.continuous_ofReal.comp_continuousOn hW).mul hθc
  let c : ℕ → ℂ → ℝ := fun j s => max 0 (min 1 (((j : ℝ) + 1) * Metric.infDist s Sᶜ - 1))
  have hc : ∀ j s, cutoff S j s = (c j s : ℂ) := fun j s => rfl
  have hc0 : ∀ j s, 0 ≤ c j s := fun j s => le_max_left _ _
  have hcm : ∀ j, Continuous (c j) := fun j => by
    have := Complex.continuous_re.comp (continuous_cutoff S j)
    exact this
  set C : ℝ := (∫ s in S, W s * ‖P s‖) + Real.pi * ∫ u in F ⁻¹' S, W (F u) * ‖G u‖ ∂ν with hC
  have hq0 : ∀ s, 0 ≤ q s := fun s => div_nonneg (by positivity) (hp s).le
  have hqc : ContinuousOn q S := (he.norm.pow 2).div (continuousOn_const.add he.norm)
    fun s _ => (hp s).ne'
  have hcS : ∀ j s, s ∉ S → c j s = 0 := by
    intro j s hs
    have : cutoff S j s = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hs (tsupport_cutoff_subset' S j h)
    rw [hc] at this; exact_mod_cast this
  have hnb : ∀ j s, s ∈ S → ‖cutoff S j s * ((W s : ℂ) * θ s)‖ ≤ W s := by
    intro j s hs
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 s hs)]
    calc _ ≤ 1 * (W s * 1) := by
          gcongr
          · exact mul_nonneg (hW0 s hs) (norm_nonneg _)
          · exact norm_cutoff_le S j s
          · exact hW0 s hs
          · exact hθ1 s
      _ = _ := by ring
  have hz : ∀ j s, s ∉ S → cutoff S j s * ((W s : ℂ) * θ s) = 0 := fun j s hs => by
    rw [hc, hcS j s hs]; simp
  -- each approximation is integrable with integral `≤ C`
  have hcont : ∀ j, Continuous (fun s => c j s * (W s * q s)) := by
    intro j
    have h1 := continuous_cutoff_mul hS
      (Complex.continuous_ofReal.comp_continuousOn (hW.mul hqc)) j
    have h2 := Complex.continuous_re.comp h1
    refine h2.congr fun s => ?_
    simp [hc, ← Complex.ofReal_mul]
  have hcpt : ∀ j, HasCompactSupport (fun s => c j s * (W s * q s)) := by
    intro j
    refine HasCompactSupport.intro (Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport
      (cutoff S j)) (hSb.subset (tsupport_cutoff_subset' S j))) fun s hs => ?_
    have : cutoff S j s = 0 := image_eq_zero_of_notMem_tsupport hs
    rw [hc] at this
    have h' : c j s = 0 := by exact_mod_cast this
    simp [h']
  have hle : ∀ j, ∫ s, c j s * (W s * q s) ≤ C := by
    intro j
    obtain ⟨t1, t2⟩ := cutoff_mul_test hS hSb hWc j
    have h1 := hid _ (continuous_cutoff_mul hS hWc j) t1 t2
    have h2 : ∫ s, cutoff S j s * ((W s : ℂ) * θ s) * e s =
        ((∫ s, c j s * (W s * q s) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only
      rw [hc, mul_assoc, mul_assoc, hθe]; push_cast; ring
    rw [h2] at h1
    have h3 : ∫ s, c j s * (W s * q s) ≤ ‖((∫ s, c j s * (W s * q s) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real]; exact le_abs_self _
    refine h3.trans ?_
    rw [← h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, hC]
    gcongr
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
        (fun s hs => by rw [hz j s hs, zero_mul])]
      refine norm_integral_le_of_norm_le hP ((ae_restrict_iff' hSm).2 (ae_of_all _ fun s hs => ?_))
      rw [norm_mul]
      gcongr
      exact hnb j s hs
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := F ⁻¹' S)
        (fun u hu => by rw [hz j _ hu, zero_mul])]
      refine norm_integral_le_of_norm_le hG ((ae_restrict_iff' hFS).2 (ae_of_all _ fun u hu => ?_))
      rw [norm_mul]
      gcongr
      exact hnb j _ hu
  -- Fatou
  have hfat : ∫⁻ s in S, ENNReal.ofReal (W s * q s) ≤ ENNReal.ofReal C := by
    have hlim : ∀ s ∈ S, Tendsto (fun j => ENNReal.ofReal (c j s * (W s * q s))) atTop
        (𝓝 (ENNReal.ofReal (W s * q s))) := by
      intro s hs
      refine ENNReal.tendsto_ofReal ?_
      have h1 := tendsto_cutoff hS hne hs
      have h2 := (Complex.continuous_re.tendsto _).comp h1
      have h3 : Tendsto (fun j => c j s) atTop (𝓝 1) := by simpa [Function.comp_def, hc] using h2
      simpa using h3.mul_const (W s * q s)
    calc ∫⁻ s in S, ENNReal.ofReal (W s * q s)
        = ∫⁻ s in S, liminf (fun j => ENNReal.ofReal (c j s * (W s * q s))) atTop := by
          refine setLIntegral_congr_fun hSm fun s hs => ?_
          exact (hlim s hs).liminf_eq.symm
      _ ≤ liminf (fun j => ∫⁻ s in S, ENNReal.ofReal (c j s * (W s * q s))) atTop :=
          lintegral_liminf_le fun j => (hcont j).measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨j, hj⟩ := hb.exists
          refine hj.trans ?_
          have hnn : ∀ s, 0 ≤ c j s * (W s * q s) := fun s => by
            by_cases hs : s ∈ S
            · exact mul_nonneg (hc0 _ _) (mul_nonneg (hW0 s hs) (hq0 s))
            · rw [hcS j s hs, zero_mul]
          calc _ ≤ ∫⁻ s, ENNReal.ofReal (c j s * (W s * q s)) := setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal (∫ s, c j s * (W s * q s)) :=
              (ofReal_integral_eq_lintegral_ofReal
                ((hcont j).integrable_of_hasCompactSupport (hcpt j)) (ae_of_all _ hnn)).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (hle j)
  have hWq : IntegrableOn (fun s => W s * q s) S := by
    refine ⟨((hW.mul hqc).aestronglyMeasurable hSm), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' hSm).2 (ae_of_all _ fun s hs =>
      mul_nonneg (hW0 s hs) (hq0 s)))]
    exact hfat.trans_lt ENNReal.ofReal_lt_top
  refine Integrable.mono' (hWq.add hWi)
    (((Complex.continuous_ofReal.comp_continuousOn hW).mul he).aestronglyMeasurable hSm)
    ((ae_restrict_iff' hSm).2 (ae_of_all _ fun s hs => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 s hs)]
  have h1 : ‖e s‖ ≤ q s + 1 := by
    simp only [q]
    rw [← sub_le_iff_le_add, le_div_iff₀ (hp s)]
    nlinarith [norm_nonneg (e s)]
  calc W s * ‖e s‖ ≤ W s * (q s + 1) := by gcongr; exact hW0 s hs
    _ = _ := by simp only [Pi.add_apply]; ring

open LayerA in
theorem tendsto_cutoff_integral {γ : Type*} [MeasurableSpace γ] (m : Measure γ) (T h : γ → ℂ)
    (hS : IsOpen S) (hSb : Bornology.IsBounded S) {W : ℂ → ℂ} (hT : Measurable T)
    (hi : IntegrableOn (fun a => W (T a) * h a) (T ⁻¹' S) m) :
    Tendsto (fun j => ∫ a, (cutoff S j (T a) * W (T a)) * h a ∂m) atTop
        (𝓝 (∫ a in T ⁻¹' S, W (T a) * h a ∂m)) := by
  have hSm := hS.measurableSet
  have hne := compl_nonempty_of_bounded hSb
  have hz : ∀ j s, s ∉ S → cutoff S j s = 0 := fun j s hs =>
    image_eq_zero_of_notMem_tsupport fun h => hs (tsupport_cutoff_subset' S j h)
  have hTS : MeasurableSet (T ⁻¹' S) := hT hSm
  have h1 : ∀ j, ∫ a, (cutoff S j (T a) * W (T a)) * h a ∂m =
      ∫ a in T ⁻¹' S, cutoff S j (T a) * (W (T a) * h a) ∂m := by
    intro j
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T ⁻¹' S)
      (fun a ha => by rw [hz j _ ha, zero_mul, zero_mul])]
    exact integral_congr_ae (ae_of_all _ fun a => by simp only; ring)
  simp_rw [h1]
  refine tendsto_integral_of_dominated_convergence (fun a => ‖W (T a) * h a‖) (fun j => ?_)
    hi.norm (fun j => ae_of_all _ fun a => ?_) ((ae_restrict_iff' hTS).2 (ae_of_all _ ?_))
  · exact ((continuous_cutoff S j).measurable.comp hT).aestronglyMeasurable.mul hi.1
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff_le S j _)
  · intro a ha
    simpa using (tendsto_cutoff hS hne ha).mul_const (W (T a) * h a)

open LayerA in
theorem weighted_identity' (hS : IsOpen S) (hSb : Bornology.IsBounded S) (hF : Measurable F)
    (hid : ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ S →
      (∫ s, φ s * P s) + (Real.pi : ℂ) * ∫ u, φ (F u) * G u ∂ν = ∫ s, φ s * e s)
    {W : ℂ → ℂ} (hW : ContinuousOn W S)
    (hP : IntegrableOn (fun s => W s * P s) S)
    (hG : IntegrableOn (fun u => W (F u) * G u) (F ⁻¹' S) ν)
    (he : IntegrableOn (fun s => W s * e s) S) :
    (∫ s in S, W s * P s) + (Real.pi : ℂ) * ∫ u in F ⁻¹' S, W (F u) * G u ∂ν =
      ∫ s in S, W s * e s := by
  have hSm := hS.measurableSet
  have hFS : MeasurableSet (F ⁻¹' S) := hF hSm
  have hne := compl_nonempty_of_bounded hSb
  have k1 := tendsto_cutoff_integral volume id P hS hSb measurable_id hP
  have k2 := tendsto_cutoff_integral volume id e hS hSb measurable_id he
  have k3 := tendsto_cutoff_integral ν F G hS hSb hF hG
  simp only [preimage_id, id] at k1 k2
  refine tendsto_nhds_unique ((k1.add (k3.const_mul _)).congr fun j => ?_) k2
  obtain ⟨t1, t2⟩ := cutoff_mul_test hS hSb hW j
  exact hid _ (continuous_cutoff_mul hS hW j) t1 t2

end SemialgMoments

end
