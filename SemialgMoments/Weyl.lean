module

public import Problem26.DbarUnique
public import Problem26.CauchyTransform
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weyl's lemma for push-forward functionals

Let `V ⊆ ℂ` be open and `Λ φ = ∫ φ(T a) h(a) dμ` locally finite on `V` with `Λ(∂̄X) = 0` for all
`X ∈ C_c^∞(V)`. Then `Λ φ = ∫ φ e` for a holomorphic function `e` on `V` (`weyl`).
-/

open MeasureTheory Metric Set Filter Topology Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- `∂̄ (X Y) = X ∂̄Y + Y ∂̄X`. -/
theorem dbar_mul {X Y : ℂ → ℂ} {s : ℂ} (hX : DifferentiableAt ℝ X s) (hY : DifferentiableAt ℝ Y s) :
    dbar (fun z => X z * Y z) s = X s * dbar Y s + Y s * dbar X s := by
  simp only [dbar]
  rw [fderiv_fun_mul hX hY]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem tsupport_dbar_subset (X : ℂ → ℂ) : tsupport (dbar X) ⊆ tsupport X := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
  by_contra h
  apply hz
  have : fderiv ℝ X z = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
    h (tsupport_fderiv_subset ℝ h')
  simp [dbar, this]

/-- The Cauchy solution of `∂̄u = φ`. -/
def cauchySol (φ : ℂ → ℂ) (ζ : ℂ) : ℂ := (Real.pi : ℂ)⁻¹ * ∫ s, φ s * (ζ - s)⁻¹

theorem locallyIntegrable_inv : LocallyIntegrable (fun z : ℂ => z⁻¹) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have := integrableOn_inv_sub hR hK.measurableSet (z := 0) (M := 0) (by simp)
  simpa using this

theorem cauchySol_eq_conv (φ : ℂ → ℂ) :
    cauchySol φ = fun ζ => (Real.pi : ℂ)⁻¹ *
      convolution φ (fun z : ℂ => z⁻¹) (ContinuousLinearMap.mul ℝ ℂ) volume ζ := by
  ext ζ
  simp [cauchySol, convolution_def]

theorem contDiff_cauchySol {φ : ℂ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ (⊤ : ℕ∞) (cauchySol φ) := by
  rw [cauchySol_eq_conv]
  exact contDiff_const.mul (hc.contDiff_convolution_left _ hφ locallyIntegrable_inv)

theorem dbar_cauchySol {φ : ℂ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (ζ : ℂ) :
    dbar (cauchySol φ) ζ = φ ζ := by
  have h1 : HasFDerivAt (convolution φ (fun z : ℂ => z⁻¹) (ContinuousLinearMap.mul ℝ ℂ) volume)
      (convolution (fderiv ℝ φ) (fun z : ℂ => z⁻¹)
        ((ContinuousLinearMap.mul ℝ ℂ).precompL ℂ) volume ζ) ζ :=
    hc.hasFDerivAt_convolution_left _ (hφ.of_le (by simp)) locallyIntegrable_inv ζ
  have hex : ConvolutionExistsAt (fderiv ℝ φ) (fun z : ℂ => z⁻¹) ζ
      ((ContinuousLinearMap.mul ℝ ℂ).precompL ℂ) volume :=
    (hc.fderiv ℝ).convolutionExists_left _ (continuous_fderiv_of_testFn hφ)
      locallyIntegrable_inv ζ
  have hv : ∀ v : ℂ, (convolution (fderiv ℝ φ) (fun z : ℂ => z⁻¹)
        ((ContinuousLinearMap.mul ℝ ℂ).precompL ℂ) volume ζ) v
      = ∫ s, fderiv ℝ φ s v * (ζ - s)⁻¹ := by
    intro v
    rw [convolution_def, ContinuousLinearMap.integral_apply hex]
    simp [ContinuousLinearMap.precompL_apply]
  have hi : ∀ v : ℂ, Integrable (fun s => fderiv ℝ φ s v * (ζ - s)⁻¹) := by
    intro v
    have := (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hex
    simpa [ContinuousLinearMap.precompL_apply] using this
  rw [cauchySol_eq_conv]
  simp only [dbar]
  rw [(h1.const_mul ((Real.pi : ℂ)⁻¹)).fderiv]
  simp only [smul_apply, smul_eq_mul, hv]
  have h2 := integral_dbar_mul_inv_sub φ hφ hc ζ
  have h3 : ∫ s, dbar φ s * (s - ζ)⁻¹ = -((∫ s, fderiv ℝ φ s 1 * (ζ - s)⁻¹) +
      Complex.I * ∫ s, fderiv ℝ φ s Complex.I * (ζ - s)⁻¹) / 2 := by
    rw [← integral_const_mul, ← integral_add (hi 1) ((hi _).const_mul _), ← integral_neg,
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [dbar]
    rw [← neg_sub ζ s, inv_neg]
    ring
  rw [h3] at h2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at h2 ⊢
  linear_combination -h2

/-- The real bump as a complex function. -/
def cutC {p : ℂ} (b : ContDiffBump p) (z : ℂ) : ℂ := ((b z : ℝ) : ℂ)

theorem contDiff_cutC {p : ℂ} (b : ContDiffBump p) : ContDiff ℝ (⊤ : ℕ∞) (cutC b) :=
  Complex.ofRealCLM.contDiff.comp b.contDiff

theorem tsupport_cutC {p : ℂ} (b : ContDiffBump p) : tsupport (cutC b) ⊆ closedBall p b.rOut := by
  have := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero b
  rw [b.tsupport_eq] at this
  exact this

theorem hasCompactSupport_cutC {p : ℂ} (b : ContDiffBump p) : HasCompactSupport (cutC b) :=
  b.hasCompactSupport.comp_left Complex.ofReal_zero

theorem dbar_cutC_eq_zero {p : ℂ} (b : ContDiffBump p) {z : ℂ} (hz : z ∈ ball p b.rIn) :
    dbar (cutC b) z = 0 := by
  have : cutC b =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    simp [cutC, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
  simp [dbar, this.fderiv_eq]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {T h : α → ℂ}

theorem weyl_local (hT : Measurable T) (hh : AEStronglyMeasurable h μ) {V : Set ℂ}
    (hloc : ∀ K, IsCompact K → K ⊆ V → IntegrableOn h (T ⁻¹' K) μ)
    (hdbar : ∀ X : ℂ → ℂ, IsTestFn V X → ∫ a, dbar X (T a) * h a ∂μ = 0)
    {p : ℂ} {r : ℝ} (hr : 0 < r) (hV : closedBall p (3 * r) ⊆ V) :
    ∃ e : ℂ → ℂ, DifferentiableOn ℂ e (ball p r) ∧
      ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball p r →
        ∫ a, φ (T a) * h a ∂μ = ∫ s, φ s * e s := by
  let b : ContDiffBump p := ⟨2 * r, 3 * r, by positivity, by linarith⟩
  set k := dbar (cutC b) with hk
  have hkc : Continuous k := continuous_dbar (contDiff_cutC b)
  have hks : HasCompactSupport k := hasCompactSupport_dbar (hasCompactSupport_cutC b)
  set K := closedBall p (3 * r)
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hkK : ∀ z ∉ K, k z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h' =>
    hz (tsupport_cutC b (tsupport_dbar_subset _ h'))
  have hkB : ∀ z ∈ ball p (2 * r), k z = 0 := fun z hz => dbar_cutC_eq_zero b hz
  have hKi := hloc K hKc hV
  have hkh : Integrable (fun a => k (T a) * h a) μ := integrable_pf hT hh hkc hKc hkK hKi
  -- the kernel bound
  have hfar : ∀ z s, k z ≠ 0 → s ∈ ball p r → r ≤ ‖z - s‖ := by
    intro z s hz hs
    have h1 : 2 * r ≤ dist z p := by
      by_contra hlt
      exact hz (hkB z (by rw [mem_ball]; linarith))
    have h2 : dist s p < r := hs
    have h3 := dist_triangle z s p
    rw [← dist_eq_norm]; linarith
  let e : ℂ → ℂ := fun s => -((Real.pi : ℂ)⁻¹ * ∫ a, (T a - s)⁻¹ * (k (T a) * h a) ∂μ)
  have hmeas : ∀ s, AEStronglyMeasurable (fun a => (T a - s)⁻¹ * (k (T a) * h a)) μ := fun s =>
    (hT.sub_const s).inv.aestronglyMeasurable.mul hkh.aestronglyMeasurable
  have hbd : ∀ s ∈ ball p r, ∀ a, ‖(T a - s)⁻¹ * (k (T a) * h a)‖ ≤ r⁻¹ * ‖k (T a) * h a‖ := by
    intro s hs a
    rcases eq_or_ne (k (T a)) 0 with h0 | h0
    · simp [h0]
    · rw [norm_mul, norm_inv]
      gcongr
      exact hfar _ _ h0 hs
  refine ⟨e, ?_, ?_⟩
  · -- holomorphic
    intro s₀ hs₀
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 isOpen_ball s₀ hs₀
    have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
      (F := fun s a => (T a - s)⁻¹ * (k (T a) * h a))
      (F' := fun s a => ((T a - s) ^ 2)⁻¹ * (k (T a) * h a)) (x₀ := s₀)
      (bound := fun a => (r ^ 2)⁻¹ * ‖k (T a) * h a‖) (s := ball s₀ ε) (ball_mem_nhds _ hε)
      (Eventually.of_forall hmeas) ?_ ?_ ?_ ?_ ?_).2
    · exact ((this.const_mul _).neg).differentiableAt.differentiableWithinAt
    · exact (hkh.norm.const_mul r⁻¹).mono' (hmeas s₀) (ae_of_all _ (hbd s₀ hs₀))
    · exact ((hT.sub_const s₀).pow_const 2).inv.aestronglyMeasurable.mul hkh.aestronglyMeasurable
    · refine ae_of_all _ fun a s hs => ?_
      rcases eq_or_ne (k (T a)) 0 with h0 | h0
      · simp [h0]
      · rw [norm_mul, norm_inv, norm_pow]
        gcongr
        exact hfar _ _ h0 (hεs hs)
    · exact hkh.norm.const_mul _
    · refine ae_of_all _ fun a s hs => ?_
      rcases eq_or_ne (k (T a)) 0 with h0 | h0
      · simpa [h0] using hasDerivAt_const s (0 : ℂ)
      · have hne : T a - s ≠ 0 := by
          have := hfar _ _ h0 (hεs hs)
          intro h'; rw [h', norm_zero] at this; linarith
        have h1 : HasDerivAt (fun s => T a - s) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub (T a)
        have h2 := (h1.inv hne).mul_const (k (T a) * h a)
        refine h2.congr_deriv ?_
        simp [div_eq_mul_inv]
  · intro φ hφ hφc hφs
    set u := cauchySol φ
    have hu : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_cauchySol hφ hφc
    have hX : IsTestFn V (fun z => cutC b z * u z) := by
      refine ⟨(contDiff_cutC b).mul hu, (hasCompactSupport_cutC b).mul_right, ?_⟩
      exact (tsupport_mul_subset_left).trans ((tsupport_cutC b).trans hV)
    have hdX : ∀ z, dbar (fun z => cutC b z * u z) z = φ z + u z * k z := by
      intro z
      rw [dbar_mul ((contDiff_cutC b).differentiable (by simp) z) (hu.differentiable (by simp) z),
        dbar_cauchySol hφ hφc]
      congr 1
      by_cases hz : z ∈ tsupport φ
      · have : z ∈ closedBall p (2 * r) := by
          have := hφs hz; rw [mem_ball] at this; rw [mem_closedBall]; linarith
        simp [cutC, b.one_of_mem_closedBall this]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    have h0 := hdbar _ hX
    simp_rw [hdX] at h0
    have i1 : Integrable (fun a => φ (T a) * h a) μ := by
      refine integrable_pf hT hh hφ.continuous hKc (fun z hz => ?_) hKi
      refine image_eq_zero_of_notMem_tsupport fun h' => hz ?_
      exact ball_subset_closedBall (ball_subset_ball (by linarith) (hφs h'))
    have i2 : Integrable (fun a => u (T a) * k (T a) * h a) μ :=
      integrable_pf (φ := fun z => u z * k z) hT hh (hu.continuous.mul hkc) hKc
        (fun z hz => by simp [hkK z hz]) hKi
    have h1 : ∫ a, φ (T a) * h a ∂μ = -∫ a, u (T a) * k (T a) * h a ∂μ := by
      have : (fun a => (φ (T a) + u (T a) * k (T a)) * h a) =
        fun a => φ (T a) * h a + u (T a) * k (T a) * h a := by ext a; ring
      rw [this, integral_add i1 i2] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [h1]
    -- Fubini
    have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
    have hF : Integrable (Function.uncurry fun (a : α) (s : ℂ) =>
        φ s * ((T a - s)⁻¹ * (k (T a) * h a))) (μ.prod volume) := by
      have hdom : Integrable (fun q : α × ℂ => r⁻¹ * (‖k (T q.1) * h q.1‖ * ‖φ q.2‖))
          (μ.prod volume) := (hkh.norm.mul_prod hφi.norm).const_mul _
      refine hdom.mono' ?_ (ae_of_all _ fun q => ?_)
      · exact (hφ.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
          (((hT.comp measurable_fst).sub measurable_snd).inv.aestronglyMeasurable.mul
            hkh.aestronglyMeasurable.comp_fst)
      · simp only [Function.uncurry]
        by_cases hs : q.2 ∈ tsupport φ
        · rw [norm_mul]
          have := hbd q.2 (hφs hs) q.1
          calc _ ≤ ‖φ q.2‖ * (r⁻¹ * ‖k (T q.1) * h q.1‖) := by gcongr
            _ = _ := by ring
        · simp [image_eq_zero_of_notMem_tsupport hs]
    have h2 := integral_integral_swap hF
    have h3 : ∫ a, u (T a) * k (T a) * h a ∂μ =
        (Real.pi : ℂ)⁻¹ * ∫ a, (∫ s, φ s * ((T a - s)⁻¹ * (k (T a) * h a))) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only [u, cauchySol]
      rw [mul_assoc, mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only; ring
    rw [h3, h2, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [e]
    rw [integral_const_mul]; ring

/-- Two continuous functions on an open set which agree as functionals on small test functions
agree. -/
theorem eq_of_integral_test_eq {U : Set ℂ} (hU : IsOpen U) {e₁ e₂ : ℂ → ℂ}
    (h₁ : ContinuousOn e₁ U) (h₂ : ContinuousOn e₂ U)
    (h : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ s, φ s * e₁ s = ∫ s, φ s * e₂ s) : EqOn e₁ e₂ U := by
  have key : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ U → e₁ x - e₂ x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (E := ℂ) (F := ℂ)
      ((h₁.sub h₂).locallyIntegrableOn hU.measurableSet) ?_
    intro g hg hgc hgs
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (fun s => (g s : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have hgc' : HasCompactSupport (fun s => (g s : ℂ)) := hgc.comp_left Complex.ofReal_zero
    have hts : tsupport (fun s => (g s : ℂ)) ⊆ U :=
      (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero g).trans hgs
    have := h _ hg' hgc' hts
    have hi : ∀ e : ℂ → ℂ, ContinuousOn e U → Integrable (fun s => (g s : ℂ) * e s) := by
      intro e he
      refine (continuous_iff_continuousAt.2 fun x => ?_).integrable_of_hasCompactSupport
        hgc'.mul_right
      by_cases hx : x ∈ U
      · exact hg'.continuous.continuousAt.mul (he.continuousAt (hU.mem_nhds hx))
      · have : (fun s => (g s : ℂ) * e s) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
            (fun h' => hx (hts h') : x ∉ tsupport (fun s => (g s : ℂ)))] with y hy
          simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul]
        exact continuousAt_const.congr this.symm
    simp only [Complex.real_smul, mul_sub]
    rw [integral_sub (hi _ h₁) (hi _ h₂), this, sub_self]
  have h3 : e₁ =ᵐ[volume.restrict U] e₂ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
    filter_upwards [key] with x hx hxU using sub_eq_zero.1 (hx hxU)
  exact Measure.eqOn_open_of_ae_eq h3 hU h₁ h₂

/-- **Weyl's lemma.** -/
theorem weyl (hT : Measurable T) (hh : AEStronglyMeasurable h μ) {V : Set ℂ} (hV : IsOpen V)
    (hloc : ∀ K, IsCompact K → K ⊆ V → IntegrableOn h (T ⁻¹' K) μ)
    (hdbar : ∀ X : ℂ → ℂ, IsTestFn V X → ∫ a, dbar X (T a) * h a ∂μ = 0) :
    ∃ e : ℂ → ℂ, DifferentiableOn ℂ e V ∧
      ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
        ∫ a, φ (T a) * h a ∂μ = ∫ s, φ s * e s := by
  have hex : ∀ p : V, ∃ r : ℝ, 0 < r ∧ ball (p : ℂ) r ⊆ V ∧ ∃ e : ℂ → ℂ,
      DifferentiableOn ℂ e (ball (p : ℂ) r) ∧
      ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball (p : ℂ) r →
        ∫ a, φ (T a) * h a ∂μ = ∫ s, φ s * e s := by
    intro p
    obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.1 hV p p.2
    have h3 : closedBall (p : ℂ) (3 * (R / 4)) ⊆ V :=
      (closedBall_subset_ball (by linarith)).trans hRV
    exact ⟨R / 4, by positivity, (ball_subset_ball (by linarith)).trans hRV,
      weyl_local hT hh hloc hdbar (by positivity) h3⟩
  choose r hr hrV e he hev using hex
  have hag : ∀ p q : V, EqOn (e p) (e q) (ball (p : ℂ) (r p) ∩ ball (q : ℂ) (r q)) := by
    intro p q
    refine eq_of_integral_test_eq (isOpen_ball.inter isOpen_ball)
      ((he p).continuousOn.mono inter_subset_left) ((he q).continuousOn.mono inter_subset_right) ?_
    intro φ h1 h2 h3
    rw [← hev p φ h1 h2 (h3.trans inter_subset_left), hev q φ h1 h2 (h3.trans inter_subset_right)]
  classical
  let E : ℂ → ℂ := fun s => if hs : s ∈ V then e ⟨s, hs⟩ s else 0
  have hE : ∀ p : V, EqOn E (e p) (ball (p : ℂ) (r p)) := by
    intro p s hs
    have hsV := hrV p hs
    simp only [E, hsV, dite_true]
    exact hag ⟨s, hsV⟩ p ⟨mem_ball_self (hr _), hs⟩
  have hEd : DifferentiableOn ℂ E V := by
    intro s hs
    have h1 := ((he ⟨s, hs⟩).congr (hE ⟨s, hs⟩)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (hr _)))
    exact h1.differentiableWithinAt
  refine ⟨E, hEd, ?_⟩
  intro φ hφ hφc hφV
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (c := fun p : V => ball (p : ℂ) (r p)) hφc.isCompact (fun _ => isOpen_ball)
    (fun p hp => mem_iUnion.2 ⟨⟨p, hφV hp⟩, mem_ball_self (hr _)⟩)
  obtain ⟨δ₀, hδ₀, hδ₀V⟩ := hφc.isCompact.exists_cthickening_subset_open hV hφV
  have hc : IsCompact (cthickening δ₀ (tsupport φ)) := hφc.isCompact.cthickening
  have hVm := hV.measurableSet
  have := lam_eq_zero_of_mollified (μ := μ) (ν := (volume.restrict V : Measure ℂ))
    (T₁ := T) (h₁ := h) (T₂ := id) (h₂ := fun s => -E s) hT hh measurable_id
    (hEd.continuousOn.aestronglyMeasurable hVm).neg hφ hφc hδ₀ (hloc _ hc hδ₀V)
    (((hEd.continuousOn.mono hδ₀V).integrableOn_compact hc).neg.mono_measure
      Measure.restrict_le_self) hδ ?_
  · have h0 : ∫ a, φ (T a) * h a ∂μ + ∫ s in V, φ s * -E s = 0 := this
    rw [eq_neg_of_add_eq_zero_left h0, ← integral_neg, ← integral_indicator hVm]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : s ∈ V
    · simp [hs]
    · simp [hs, image_eq_zero_of_notMem_tsupport fun h' => hs (hφV h')]
  · intro b hb s hs
    obtain ⟨p, hp⟩ := hleb s hs
    have hsup : tsupport (fun z => bumpC b (z - s)) ⊆ ball (p : ℂ) (r p) :=
      (tsupport_bumpC_sub b s).trans ((closedBall_subset_ball hb).trans hp)
    have h1 := hev p (fun z => bumpC b (z - s))
      ((bumpC_contDiff b).comp (contDiff_id.sub contDiff_const))
      (bumpC_sub_hasCompactSupport b s) hsup
    change ∫ a, bumpC b (T a - s) * h a ∂μ + ∫ z in V, bumpC b (z - s) * -E z = 0
    have h2 : ∫ z in V, bumpC b (z - s) * -E z = -∫ z, bumpC b (z - s) * e p z := by
      rw [← integral_indicator hVm, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ ball (p : ℂ) (r p)
      · simp [hrV p hz, hE p hz]
      · have h0 : bumpC b (z - s) = 0 := image_eq_zero_of_notMem_tsupport
          (f := fun z => bumpC b (z - s)) fun h' => hz (hsup h')
        by_cases hzV : z ∈ V <;> simp [hzV, h0]
    rw [h1, h2, add_neg_cancel]

end SemialgMoments

end
