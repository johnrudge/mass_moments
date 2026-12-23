module

public import SemialgMoments.Weyl

/-!
# The Cauchy transform of a value distribution, and its continuation

`Phi μ f g s = ∫ g/(s - f) dμ` for `f` bounded by `R` and `g` integrable. It is locally integrable,
satisfies `∂̄Φ = π ν` with `ν = f_*(g μ)`, and for `|s| > R` it is the germ `H(s) = Σ M_m s^{-m-1}`.

`exists_continuation`: a thimble current `(F, g')` for `ν` on an open `V` gives a holomorphic `e`
on `V` with `Φ ds + π F_*(g') = e ds` on `V`, and `e = Φ` on the part of `V` which `F` avoids.
-/

open MeasureTheory Metric Set Filter Topology Problem26

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {f g : α → ℂ} {R : ℝ}

/-- The Cauchy transform of `f_*(g μ)`. -/
def Phi (μ : Measure α) (f g : α → ℂ) (s : ℂ) : ℂ := ∫ x, (s - f x)⁻¹ * g x ∂μ

theorem aesm_kernel (hf : Measurable f) (hg : AEStronglyMeasurable g μ) (ν : Measure ℂ)
    [SFinite ν] :
    AEStronglyMeasurable (fun p : ℂ × α => (p.1 - f p.2)⁻¹ * g p.2) (ν.prod μ) :=
  (measurable_fst.sub (hf.comp measurable_snd)).inv.aestronglyMeasurable.mul hg.comp_snd

theorem integrable_kernel (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ)
    {K : Set ℂ} (hK : IsCompact K) :
    Integrable (fun p : ℂ × α => (p.1 - f p.2)⁻¹ * g p.2) ((volume.restrict K).prod μ) := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  have hKm := hK.measurableSet
  rw [integrable_prod_iff' (aesm_kernel hf hg.1 _)]
  refine ⟨ae_of_all _ fun x => Integrable.mul_const (integrableOn_inv_sub hR0 hKm (hfR x)) (g x), ?_⟩
  refine Integrable.mono' (hg.norm.const_mul (∫ p, kerBall (R0 + R + 1) p)) ?_
    (ae_of_all _ fun x => ?_)
  · exact (aesm_kernel hf hg.1 (volume.restrict K)).norm.prod_swap.integral_prod_right'
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul]
    rw [integral_mul_const]
    gcongr
    exact integral_norm_inv_sub_le hR0 hKm (hfR x)

theorem integrableOn_Phi (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ)
    {K : Set ℂ} (hK : IsCompact K) : IntegrableOn (Phi μ f g) K :=
  (integrable_kernel hf hfR hg hK).integral_prod_left

theorem aesm_Phi (hf : Measurable f) (hg : Integrable g μ) :
    AEStronglyMeasurable (Phi μ f g) volume :=
  (aesm_kernel hf hg.1 volume).integral_prod_right'

/-- Pairing of `Φ` with a continuous compactly supported function. -/
theorem integral_mul_Phi (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∫ s, φ s * Phi μ f g s = ∫ x, (∫ s, φ s * (s - f x)⁻¹) * g x ∂μ := by
  have h1 := integrable_kernel hf hfR hg hc.isCompact
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  have h2 : Integrable (fun p : ℂ × α => φ p.1 * ((p.1 - f p.2)⁻¹ * g p.2))
      ((volume.restrict (tsupport φ)).prod μ) :=
    h1.bdd_mul (hφ.measurable.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun p => hC p.1)
  have e1 : ∫ s, φ s * Phi μ f g s = ∫ s in tsupport φ, φ s * Phi μ f g s := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
    simp [image_eq_zero_of_notMem_tsupport hs]
  rw [e1]
  simp only [Phi, ← integral_const_mul]
  rw [integral_integral_swap h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← integral_mul_const]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
    simp [image_eq_zero_of_notMem_tsupport hs]]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only; ring

/-- `∂̄Φ = π ν`. -/
theorem integral_dbar_mul_Phi (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ)
    {X : ℂ → ℂ} (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hc : HasCompactSupport X) :
    ∫ s, dbar X s * Phi μ f g s = -(Real.pi : ℂ) * ∫ x, X (f x) * g x ∂μ := by
  rw [integral_mul_Phi hf hfR hg (continuous_dbar hX) (hasCompactSupport_dbar hc),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_dbar_mul_inv_sub X hX hc]; ring

theorem sub_norm_pos (hfR : ∀ x, ‖f x‖ ≤ R) {s : ℂ} (x : α) : ‖s‖ - R ≤ ‖s - f x‖ := by
  have := norm_sub_norm_le s (f x)
  linarith [hfR x]

theorem integrable_kernel_far (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ)
    {s : ℂ} (hs : R < ‖s‖) : Integrable (fun x => (s - f x)⁻¹ * g x) μ := by
  refine hg.bdd_mul (c := (‖s‖ - R)⁻¹) (hf.const_sub s).inv.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [norm_inv]
  have : 0 < ‖s‖ - R := by linarith
  gcongr
  exact sub_norm_pos hfR x

theorem integrable_pow_mul (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ)
    (m : ℕ) : Integrable (fun x => f x ^ m * g x) μ := by
  refine hg.bdd_mul (c := R ^ m) (hf.pow_const m).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hfR x) m

theorem norm_moment_le (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ) (m : ℕ) :
    ‖∫ x, f x ^ m * g x ∂μ‖ ≤ R ^ m * ∫ x, ‖g x‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul _) (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_pow]
  gcongr
  exact hfR x

/-- For `|s| > R`, `Φ(s) = Σ M_m s^{-m-1}`. -/
theorem hasSum_Phi (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ)
    {s : ℂ} (hs : R < ‖s‖) :
    HasSum (fun m : ℕ => (∫ x, f x ^ m * g x ∂μ) * (s⁻¹) ^ (m + 1)) (Phi μ f g s) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · have : Phi μ f g s = 0 := by simp [Phi, Measure.eq_zero_of_isEmpty μ]
    rw [this]
    simpa [Measure.eq_zero_of_isEmpty μ] using hasSum_zero (α := ℂ) (β := ℕ)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hfR x₀)
  have hs0 : 0 < ‖s‖ := hR0.trans_lt hs
  have hsne : s ≠ 0 := norm_pos_iff.1 hs0
  have hq1 : R * ‖s‖⁻¹ < 1 := by rw [← div_eq_mul_inv]; exact (div_lt_one hs0).2 hs
  have hq0 : 0 ≤ R * ‖s‖⁻¹ := by positivity
  have hint : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x * (s⁻¹) ^ (m + 1)) μ := fun m =>
    (integrable_pow_mul hf hfR hg m).mul_const _
  have hsum : Summable fun m : ℕ => ∫ x, ‖f x ^ m * g x * (s⁻¹) ^ (m + 1)‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_right (‖s‖⁻¹ * ∫ x, ‖g x‖ ∂μ))
    calc ∫ x, ‖f x ^ m * g x * (s⁻¹) ^ (m + 1)‖ ∂μ
        ≤ ∫ x, (R * ‖s‖⁻¹) ^ m * ‖s‖⁻¹ * ‖g x‖ ∂μ := by
          refine integral_mono (hint m).norm (hg.norm.const_mul _) fun x => ?_
          simp only [norm_mul, norm_pow, norm_inv]
          calc ‖f x‖ ^ m * ‖g x‖ * ‖s‖⁻¹ ^ (m + 1) ≤ R ^ m * ‖g x‖ * ‖s‖⁻¹ ^ (m + 1) := by
                gcongr; exact hfR x
            _ = _ := by ring
      _ = _ := by rw [integral_const_mul]; ring
  have := hasSum_integral_of_summable_integral_norm hint hsum
  simp only [integral_mul_const] at this
  convert this using 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hfs : ‖f x * s⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_right (hfR x) (by positivity)).trans_lt hq1
  have hne : s - f x ≠ 0 := by
    have := sub_norm_pos hfR (s := s) x
    intro h; rw [h, norm_zero] at this; linarith
  have hgeo := (hasSum_geometric_of_norm_lt_one hfs).mul_right (s⁻¹ * g x)
  have h2 : (fun m : ℕ => (f x * s⁻¹) ^ m * (s⁻¹ * g x)) =
      fun m : ℕ => f x ^ m * g x * (s⁻¹) ^ (m + 1) := by ext m; ring
  rw [h2] at hgeo
  simp only
  rw [hgeo.tsum_eq]
  have h3 : 1 - f x * s⁻¹ ≠ 0 := by
    intro h; apply hne
    have : (1 - f x * s⁻¹) * s = 0 := by rw [h, zero_mul]
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hsne] at this
    linear_combination this
  field_simp

theorem differentiableAt_Phi (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ)
    {s₀ : ℂ} (hs : R < ‖s₀‖) : DifferentiableAt ℂ (Phi μ f g) s₀ := by
  set d := (‖s₀‖ - R) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hb : ∀ s ∈ ball s₀ d, ∀ x, d ≤ ‖s - f x‖ := by
    intro s hs x
    have h1 := sub_norm_pos hfR (s := s) x
    have h2 := norm_sub_norm_le s₀ s
    rw [mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
      (F := fun s x => (s - f x)⁻¹ * g x)
      (F' := fun s x => -((s - f x) ^ 2)⁻¹ * g x) (x₀ := s₀)
      (bound := fun x => (d ^ 2)⁻¹ * ‖g x‖) (s := ball s₀ d) (ball_mem_nhds _ hd0)
      (Eventually.of_forall fun s => (hf.const_sub s).inv.aestronglyMeasurable.mul hg.1)
      (integrable_kernel_far hf hfR hg hs)
      (((hf.const_sub s₀).pow_const 2).inv.neg.aestronglyMeasurable.mul hg.1) ?_
      (hg.norm.const_mul _) ?_).2
  · exact this.differentiableAt
  · refine ae_of_all _ fun x s hs => ?_
    rw [norm_mul, norm_neg, norm_inv, norm_pow]
    gcongr
    exact hb s hs x
  · refine ae_of_all _ fun x s hs => ?_
    have hne : s - f x ≠ 0 := by
      have := hb s hs x
      intro h; rw [h, norm_zero] at this; linarith
    have h1 : HasDerivAt (fun s => s - f x) 1 s := (hasDerivAt_id s).sub_const _
    refine ((h1.inv hne).mul_const (g x)).congr_deriv ?_
    simp [div_eq_mul_inv]

/-! ## Weyl's lemma for two terms -/

theorem weyl₂ {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    {T₁ h₁ : α → ℂ} {T₂ h₂ : β → ℂ}
    (hT₁ : Measurable T₁) (hh₁ : AEStronglyMeasurable h₁ μ)
    (hT₂ : Measurable T₂) (hh₂ : AEStronglyMeasurable h₂ ν) {V : Set ℂ} (hV : IsOpen V)
    (hloc₁ : ∀ K, IsCompact K → K ⊆ V → IntegrableOn h₁ (T₁ ⁻¹' K) μ)
    (hloc₂ : ∀ K, IsCompact K → K ⊆ V → IntegrableOn h₂ (T₂ ⁻¹' K) ν)
    (hdbar : ∀ X : ℂ → ℂ, IsTestFn V X →
      ∫ a, dbar X (T₁ a) * h₁ a ∂μ + ∫ b, dbar X (T₂ b) * h₂ b ∂ν = 0) :
    ∃ e : ℂ → ℂ, DifferentiableOn ℂ e V ∧
      ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
        ∫ a, φ (T₁ a) * h₁ a ∂μ + ∫ b, φ (T₂ b) * h₂ b ∂ν = ∫ s, φ s * e s := by
  let m : Measure (α ⊕ β) := μ.map Sum.inl + ν.map Sum.inr
  let T : α ⊕ β → ℂ := Sum.elim T₁ T₂
  let h : α ⊕ β → ℂ := Sum.elim h₁ h₂
  have hl : MeasurableEmbedding (Sum.inl : α → α ⊕ β) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs => measurableSet_inl_image.2 hs⟩
  have hr : MeasurableEmbedding (Sum.inr : β → α ⊕ β) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs => measurableSet_inr_image.2 hs⟩
  have hT : Measurable T := hT₁.sumElim hT₂
  have hh : AEStronglyMeasurable h m :=
    AEStronglyMeasurable.add_measure (hl.aestronglyMeasurable_map_iff.2 hh₁)
      (hr.aestronglyMeasurable_map_iff.2 hh₂)
  have hloc : ∀ K, IsCompact K → K ⊆ V → IntegrableOn h (T ⁻¹' K) m := fun K hK hKV => by
    refine IntegrableOn.add_measure ?_ ?_
    · exact hl.integrableOn_map_iff.2 (hloc₁ K hK hKV)
    · exact hr.integrableOn_map_iff.2 (hloc₂ K hK hKV)
  have hkey : ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x, φ (T x) * h x ∂m = ∫ a, φ (T₁ a) * h₁ a ∂μ + ∫ b, φ (T₂ b) * h₂ b ∂ν := by
    intro φ h1 h2 h3
    have hi := integrable_pf hT hh h1 h2.isCompact
      (fun z hz => image_eq_zero_of_notMem_tsupport hz) (hloc _ h2.isCompact h3)
    rw [integral_add_measure (hi.mono_measure (Measure.le_add_right le_rfl))
      (hi.mono_measure (Measure.le_add_left le_rfl)), hl.integral_map, hr.integral_map]
    rfl
  obtain ⟨e, he, hev⟩ := weyl hT hh hV hloc (fun X hX => by
    rw [hkey _ (continuous_dbar hX.1) (hasCompactSupport_dbar hX.2.1)
      ((tsupport_dbar_subset X).trans hX.2.2)]
    exact hdbar X hX)
  exact ⟨e, he, fun φ h1 h2 h3 => by rw [← hkey φ h1 h2 h3]; exact hev φ h1 h2 h3⟩

/-- **Continuation from a thimble current.** -/
theorem exists_continuation {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ) {F G : β → ℂ}
    (hF : Measurable F) (hG : AEStronglyMeasurable G ν) {V : Set ℂ} (hV : IsOpen V)
    (hloc : ∀ K, IsCompact K → K ⊆ V → IntegrableOn G (F ⁻¹' K) ν)
    (hb : ∀ X : ℂ → ℂ, IsTestFn V X → ∫ u, dbar X (F u) * G u ∂ν = ∫ x, X (f x) * g x ∂μ)
    {V' : Set ℂ} (hV' : IsOpen V') (hV'V : V' ⊆ V) (hfar : ∀ s ∈ V', R < ‖s‖)
    (hFV' : ∀ u, G u ≠ 0 → F u ∉ V') :
    ∃ e : ℂ → ℂ, DifferentiableOn ℂ e V ∧ EqOn e (Phi μ f g) V' ∧
      ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∫ s, φ s * Phi μ f g s) + (Real.pi : ℂ) * ∫ u, φ (F u) * G u ∂ν = ∫ s, φ s * e s := by
  obtain ⟨e, he, hev⟩ := weyl₂ (μ := (volume : Measure ℂ)) (ν := ν) (T₁ := id)
    (h₁ := Phi μ f g) (T₂ := F) (h₂ := fun u => (Real.pi : ℂ) * G u) measurable_id
    (aesm_Phi hf hg) hF (hG.const_mul _) hV (fun K hK _ => integrableOn_Phi hf hfR hg hK)
    (fun K hK hKV => (hloc K hK hKV).const_mul _) (fun X hX => by
      have h1 : ∫ u, dbar X (F u) * ((Real.pi : ℂ) * G u) ∂ν =
          (Real.pi : ℂ) * ∫ u, dbar X (F u) * G u ∂ν := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun u => by simp only; ring)
      simp only [id]
      rw [h1, hb X hX, integral_dbar_mul_Phi hf hfR hg hX.1 hX.2.1]; ring)
  have hev' : ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∫ s, φ s * Phi μ f g s) + (Real.pi : ℂ) * ∫ u, φ (F u) * G u ∂ν = ∫ s, φ s * e s := by
    intro φ h1 h2 h3
    rw [← hev φ h1 h2 h3, ← integral_const_mul]
    have : (fun u => φ (F u) * ((Real.pi : ℂ) * G u)) = fun u => (Real.pi : ℂ) * (φ (F u) * G u) := by
      ext u; ring
    rw [this]; simp only [id]
  refine ⟨e, he, ?_, hev'⟩
  refine eq_of_integral_test_eq hV' (he.continuousOn.mono hV'V)
    (fun s hs => (differentiableAt_Phi hf hfR hg (hfar s hs)).continuousAt.continuousWithinAt) ?_
  intro φ h1 h2 h3
  rw [← hev' φ h1.continuous h2 (h3.trans hV'V)]
  have : ∀ u, φ (F u) * G u = 0 := fun u => by
    by_cases hu : G u = 0
    · simp [hu]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hFV' u hu (h3 h)]
  simp [this]

end SemialgMoments

end
