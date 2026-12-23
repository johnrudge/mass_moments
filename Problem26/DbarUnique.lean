module

public import Problem26.Dbar
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# C1c: `∂̄`-closed push-forward functionals vanish (paper, Lemma 5.2; Mathlib only)

Let `V ⊆ ℂ` be open and preconnected, `V' ⊆ V` open and nonempty, and let
`Λ(φ) = ∫ φ(T₁ a) h₁(a) dμ + ∫ φ(T₂ b) h₂(b) dν` be a sum of two push-forward functionals which are
locally finite on `V` (`h_i` integrable on `T_i⁻¹(K)` for compact `K ⊆ V`). If `Λ(∂̄X) = 0` for all
`X ∈ C_c^∞(V)` and `Λ` vanishes on test functions supported in `V'`, then `Λ` vanishes on all
continuous compactly supported `φ` with `tsupport φ ⊆ V` (`dbar_closed_eq_zero`).

Proof (mollifier + identity theorem, no Weyl lemma): for a normed bump `χ` of radius `η`,
`e(s) = Λ(χ(· - s))` is holomorphic where defined (differentiation under the integral; the
`∂̄`-component of its derivative is `-Λ(∂̄χ(· - s)) = 0`); `Λ φ` is the limit of
`Λ(χ ⋆ φ) = ∫ φ(s) e(s) ds` (Fubini). Local vanishing propagates along the connected `V`
by the identity theorem on balls. The paper states the lemma for an abstract functional instead of a
sum of two push-forwards; the mollification is the same.
-/

@[expose] public section

noncomputable section

namespace Problem26

open MeasureTheory Metric Filter Topology Set

/-! ## One push-forward term -/

section OneTerm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T h : α → ℂ}

theorem integrable_pf (hT : Measurable T) (_hh : AEStronglyMeasurable h μ)
    {φ : ℂ → ℂ} (hφ : Continuous φ) {K : Set ℂ} (hK : IsCompact K)
    (hφK : ∀ z ∉ K, φ z = 0) (hint : IntegrableOn h (T ⁻¹' K) μ) :
    Integrable (fun a => φ (T a) * h a) μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  have hm : MeasurableSet (T ⁻¹' K) := hK.isClosed.measurableSet.preimage hT
  have : (fun a => φ (T a) * h a) = (T ⁻¹' K).indicator (fun a => φ (T a) * h a) := by
    ext a
    by_cases ha : T a ∈ K
    · simp [ha]
    · simp [ha, hφK _ ha]
  rw [this, integrable_indicator_iff hm]
  refine Integrable.bdd_mul (c := C) hint
    ((hφ.measurable.comp hT).aestronglyMeasurable.restrict) ?_
  exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun a ha => hC _ ha)

theorem norm_pf_le (hT : Measurable T)
    {φ : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hφK : ∀ z ∉ K, φ z = 0) (hint : IntegrableOn h (T ⁻¹' K) μ) {ε : ℝ}
    (hε : ∀ z, ‖φ z‖ ≤ ε) :
    ‖∫ a, φ (T a) * h a ∂μ‖ ≤ ε * ∫ a in T ⁻¹' K, ‖h a‖ ∂μ := by
  have hm : MeasurableSet (T ⁻¹' K) := hK.isClosed.measurableSet.preimage hT
  calc ‖∫ a, φ (T a) * h a ∂μ‖ ≤ ∫ a, (T ⁻¹' K).indicator (fun a => ε * ‖h a‖) a ∂μ := by
        refine norm_integral_le_of_norm_le (IntegrableOn.integrable_indicator (hint.norm.const_mul ε) hm)
          (Eventually.of_forall fun a => ?_)
        by_cases ha : T a ∈ K
        · rw [Set.indicator_of_mem (show a ∈ T ⁻¹' K from ha), norm_mul]
          exact mul_le_mul_of_nonneg_right (hε _) (norm_nonneg _)
        · rw [Set.indicator_of_notMem (show a ∉ T ⁻¹' K from ha), hφK _ ha]; simp
    _ = _ := by rw [integral_indicator hm, integral_const_mul]

theorem hasFDerivAt_pf (hT : Measurable T) (hh : AEStronglyMeasurable h μ)
    {ξ : ℂ → ℂ} (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) {r₀ : ℝ}
    (hsupp : tsupport ξ ⊆ closedBall 0 r₀) {s₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn h (T ⁻¹' closedBall s₀ (r₀ + ε)) μ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun s => ∫ a, ξ (T a - s) * h a ∂μ) L s₀ ∧
      ∀ v, L v = -∫ a, fderiv ℝ ξ (T a - s₀) v * h a ∂μ := by
  set K := closedBall s₀ (r₀ + ε)
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKm : MeasurableSet (T ⁻¹' K) := measurableSet_closedBall.preimage hT
  have hdξ : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hdξ.bounded_above_of_compact_support (hξc.fderiv ℝ)
  have hξ0 : ∀ y, r₀ < ‖y‖ → ξ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport
    (fun hy' => by have := hsupp hy'; simp at this; linarith)
  have hdξ0 : ∀ y, r₀ < ‖y‖ → fderiv ℝ ξ y = 0 := fun y hy => by
    by_contra hne
    have := hsupp (support_fderiv_subset ℝ hne)
    simp at this; linarith
  let F' : ℂ → α → ℂ →L[ℝ] ℂ := fun s a => h a • (-(fderiv ℝ ξ (T a - s)))
  have hderiv : ∀ a s, HasFDerivAt (fun s => ξ (T a - s) * h a) (F' s a) s := by
    intro a s
    have h1 : HasFDerivAt (fun s => ξ (T a - s)) (-(fderiv ℝ ξ (T a - s))) s := by
      have := ((hξ.differentiable one_ne_zero) (T a - s)).hasFDerivAt.comp s
        ((hasFDerivAt_id s).const_sub (T a))
      refine this.congr_fderiv ?_
      ext1 v; simp
    exact h1.mul_const (h a)
  set bound : α → ℝ := (T ⁻¹' K).indicator (fun a => C * ‖h a‖)
  have hbound_int : Integrable bound μ := IntegrableOn.integrable_indicator (hint.norm.const_mul C) hKm
  have hbound : ∀ a, ∀ s ∈ ball s₀ ε, ‖F' s a‖ ≤ bound a := by
    intro a s hs
    by_cases ha : T a ∈ K
    · simp only [bound, Set.indicator_of_mem (show a ∈ T ⁻¹' K from ha), F', norm_smul,
        norm_neg]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · have : r₀ < ‖T a - s‖ := by
        by_contra hle; push_neg at hle
        apply ha
        rw [mem_ball, dist_eq_norm] at hs
        show dist (T a) s₀ ≤ r₀ + ε
        rw [dist_eq_norm]
        calc ‖T a - s₀‖ ≤ ‖T a - s‖ + ‖s - s₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ r₀ + ε := by linarith
      simp [bound, Set.indicator_of_notMem (show a ∉ T ⁻¹' K from ha), F', hdξ0 _ this]
  have hmeasF : ∀ s, AEStronglyMeasurable (fun a => ξ (T a - s) * h a) μ := fun s =>
    ((hξ.continuous.measurable.comp (hT.sub_const s)).aestronglyMeasurable).mul hh
  have hmeasF' : AEStronglyMeasurable (F' s₀) μ :=
    hh.smul (hdξ.neg.comp_aestronglyMeasurable (hT.sub_const s₀).aestronglyMeasurable)
  have hF'int : Integrable (F' s₀) μ :=
    hbound_int.mono' hmeasF' (Eventually.of_forall fun a => hbound a s₀ (mem_ball_self hε))
  have hFint : Integrable (fun a => ξ (T a - s₀) * h a) μ := by
    refine integrable_pf hT hh (φ := fun z => ξ (z - s₀))
      (hξ.continuous.comp (continuous_id.sub continuous_const)) hKc ?_ hint
    intro z hz
    apply hξ0
    by_contra hle; push_neg at hle
    exact hz (show dist z s₀ ≤ r₀ + ε by rw [dist_eq_norm]; linarith)
  refine ⟨∫ a, F' s₀ a ∂μ, hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds s₀ hε)
    (Eventually.of_forall hmeasF) hFint hmeasF' (Eventually.of_forall hbound) hbound_int
    (Eventually.of_forall fun a s _ => hderiv a s), fun v => ?_⟩
  rw [ContinuousLinearMap.integral_apply hF'int, ← integral_neg]
  congr 1; ext a; simp [F', mul_comm]

end OneTerm

/-- A real-differentiable map with `∂̄`-component `0` is complex differentiable. -/
theorem differentiableAt_of_dbar_zero {e : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {s : ℂ} (h : HasFDerivAt e L s)
    (hL : L 1 + Complex.I * L Complex.I = 0) : DifferentiableAt ℂ e s := by
  have hI : L Complex.I = Complex.I * L 1 := by
    linear_combination (-Complex.I) * hL + (L Complex.I) * Complex.I_sq
  have key : ∀ v : ℂ, L v = v * L 1 := by
    intro v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hI, Complex.real_smul, Complex.real_smul]
    simp only [Complex.real_smul, mul_one]
    ring
  refine ⟨ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L 1), ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  refine h.congr_left fun v => ?_
  simp [key v]

/-! ## Bumps -/

/-- The complex-valued normed bump. -/
def bumpC (b : ContDiffBump (0 : ℂ)) (z : ℂ) : ℂ := ((b.normed volume z : ℝ) : ℂ)

theorem bumpC_contDiff (b : ContDiffBump (0 : ℂ)) {n : ℕ∞} : ContDiff ℝ n (bumpC b) :=
  Complex.ofRealCLM.contDiff.comp b.contDiff_normed

theorem bumpC_tsupport (b : ContDiffBump (0 : ℂ)) : tsupport (bumpC b) ⊆ closedBall 0 b.rOut := by
  have := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (b.normed volume)
  rw [b.tsupport_normed_eq] at this
  exact this

theorem bumpC_hasCompactSupport (b : ContDiffBump (0 : ℂ)) : HasCompactSupport (bumpC b) :=
  b.hasCompactSupport_normed.comp_left Complex.ofReal_zero

theorem bumpC_eq_zero (b : ContDiffBump (0 : ℂ)) {y : ℂ} (hy : b.rOut < ‖y‖) : bumpC b y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => by
    have := bumpC_tsupport b h; simp at this; linarith

theorem tsupport_bumpC_sub (b : ContDiffBump (0 : ℂ)) (s : ℂ) :
    tsupport (fun z => bumpC b (z - s)) ⊆ closedBall s b.rOut := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  by_contra h
  rw [mem_closedBall, dist_eq_norm, not_le] at h
  exact hz (bumpC_eq_zero b h)

theorem bumpC_sub_hasCompactSupport (b : ContDiffBump (0 : ℂ)) (s : ℂ) :
    HasCompactSupport (fun z => bumpC b (z - s)) :=
  HasCompactSupport.intro (isCompact_closedBall s b.rOut) fun z hz =>
    image_eq_zero_of_notMem_tsupport (f := fun z => bumpC b (z - s))
      fun h => hz (tsupport_bumpC_sub b s h)

theorem bumpC_sub_continuous (b : ContDiffBump (0 : ℂ)) (s : ℂ) :
    Continuous (fun z => bumpC b (z - s)) :=
  (bumpC_contDiff b (n := 0)).continuous.comp (continuous_id.sub continuous_const)

theorem isTestFn_bumpC_sub {V : Set ℂ} (b : ContDiffBump (0 : ℂ)) (s : ℂ)
    (hV : closedBall s b.rOut ⊆ V) : IsTestFn V (fun z => bumpC b (z - s)) :=
  ⟨(bumpC_contDiff b).comp (contDiff_id.sub contDiff_const), bumpC_sub_hasCompactSupport b s,
    (tsupport_bumpC_sub b s).trans hV⟩

theorem dbar_bumpC_sub (b : ContDiffBump (0 : ℂ)) (s y : ℂ) :
    dbar (fun z => bumpC b (z - s)) y = dbar (bumpC b) (y - s) := by
  simp only [dbar, fderiv_comp_sub]

/-! ## Fubini: `Λ(χ ⋆ φ) = ∫ φ(s) Λ(χ(· - s)) ds` for one term -/

section Conv

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T h : α → ℂ}

theorem conv_eq (b : ContDiffBump (0 : ℂ)) (φ : ℂ → ℂ) (z : ℂ) :
    convolution (b.normed volume) φ (ContinuousLinearMap.lsmul ℝ ℝ) volume z
      = ∫ s, bumpC b (z - s) * φ s := by
  rw [convolution_def, ← integral_sub_left_eq_self _ volume z]
  congr 1; ext s
  simp [bumpC, Complex.real_smul]

theorem pf_conv [SFinite μ] (hT : Measurable T) (hh : AEStronglyMeasurable h μ)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (b : ContDiffBump (0 : ℂ))
    {K' : Set ℂ} (hK' : ∀ s ∈ tsupport φ, ∀ z, ‖z - s‖ ≤ b.rOut → z ∈ K')
    (hK'm : MeasurableSet K') (hint : IntegrableOn h (T ⁻¹' K') μ) :
    Integrable (fun s => φ s * ∫ a, bumpC b (T a - s) * h a ∂μ) ∧
    ∫ a, convolution (b.normed volume) φ (ContinuousLinearMap.lsmul ℝ ℝ) volume (T a) * h a ∂μ
      = ∫ s, φ s * ∫ a, bumpC b (T a - s) * h a ∂μ := by
  obtain ⟨Cb, hCb⟩ := (bumpC_contDiff b (n := 0)).continuous.bounded_above_of_compact_support
    (bumpC_hasCompactSupport b)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  let G : α × ℂ → ℂ := fun p => bumpC b (T p.1 - p.2) * φ p.2 * h p.1
  have hm : MeasurableSet (T ⁻¹' K') := hK'm.preimage hT
  have hGmeas : AEStronglyMeasurable G (μ.prod volume) := by
    refine (((bumpC_contDiff b (n := 0)).continuous.measurable.comp
      ((hT.comp measurable_fst).sub measurable_snd)).aestronglyMeasurable.mul
      (hφ.measurable.comp measurable_snd).aestronglyMeasurable).mul ?_
    exact hh.comp_fst
  have hGint : Integrable G (μ.prod volume) := by
    refine Integrable.mono' ((IntegrableOn.integrable_indicator (hint.norm.const_mul Cb) hm).mul_prod
      (hφ.integrable_of_hasCompactSupport hφc).norm) hGmeas (Eventually.of_forall fun p => ?_)
    have hbnd : 0 ≤ (T ⁻¹' K').indicator (fun a => Cb * ‖h a‖) p.1 * ‖φ p.2‖ :=
      mul_nonneg (Set.indicator_nonneg (fun _ _ => mul_nonneg hCb0 (norm_nonneg _)) p.1)
        (norm_nonneg _)
    simp only [G, norm_mul]
    by_cases hp : φ p.2 = 0
    · calc _ = (0 : ℝ) := by simp [hp]
        _ ≤ _ := hbnd
    by_cases hb : bumpC b (T p.1 - p.2) = 0
    · calc _ = (0 : ℝ) := by simp [hb]
        _ ≤ _ := hbnd
    have hle : ‖T p.1 - p.2‖ ≤ b.rOut := by
      by_contra hc; exact hb (bumpC_eq_zero b (not_le.1 hc))
    have hTK : T p.1 ∈ K' := hK' p.2 (subset_tsupport _ hp) _ hle
    rw [Set.indicator_of_mem (show p.1 ∈ T ⁻¹' K' from hTK)]
    have := hCb (T p.1 - p.2)
    calc ‖bumpC b (T p.1 - p.2)‖ * ‖φ p.2‖ * ‖h p.1‖ ≤ Cb * ‖φ p.2‖ * ‖h p.1‖ := by gcongr
      _ = Cb * ‖h p.1‖ * ‖φ p.2‖ := by ring
  have hfib : ∀ s, ∫ a, G (a, s) ∂μ = φ s * ∫ a, bumpC b (T a - s) * h a ∂μ := by
    intro s
    rw [← integral_const_mul]
    congr 1; ext a; simp only [G]; ring
  refine ⟨(hGint.integral_prod_right).congr (Eventually.of_forall hfib), ?_⟩
  have hL : ∀ a, convolution (b.normed volume) φ (ContinuousLinearMap.lsmul ℝ ℝ) volume (T a)
      * h a = ∫ s, G (a, s) := by
    intro a
    rw [conv_eq, ← integral_mul_const]
  simp_rw [hL, ← hfib]
  exact integral_integral_swap (f := fun a s => G (a, s)) hGint

end Conv

/-! ## The two-term functional -/

section Two

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {T₁ h₁ : α → ℂ} {T₂ h₂ : β → ℂ}

/-- `Λ(φ) = ∫ φ(T₁) h₁ dμ + ∫ φ(T₂) h₂ dν`. -/
def Lam (μ : Measure α) (ν : Measure β) (T₁ h₁ : α → ℂ) (T₂ h₂ : β → ℂ) (φ : ℂ → ℂ) : ℂ :=
  ∫ a, φ (T₁ a) * h₁ a ∂μ + ∫ b, φ (T₂ b) * h₂ b ∂ν

/-- Approximation step: if `Λ(χ(· - s)) = 0` for all small bumps `χ` and `s ∈ tsupport φ`,
then `Λ φ = 0`. -/
theorem lam_eq_zero_of_mollified [SFinite μ] [SFinite ν]
    (hT₁ : Measurable T₁) (hh₁ : AEStronglyMeasurable h₁ μ)
    (hT₂ : Measurable T₂) (hh₂ : AEStronglyMeasurable h₂ ν)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hint₁ : IntegrableOn h₁ (T₁ ⁻¹' cthickening δ₀ (tsupport φ)) μ)
    (hint₂ : IntegrableOn h₂ (T₂ ⁻¹' cthickening δ₀ (tsupport φ)) ν)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hvan : ∀ b : ContDiffBump (0 : ℂ), b.rOut < η₀ → ∀ s ∈ tsupport φ,
      Lam μ ν T₁ h₁ T₂ h₂ (fun z => bumpC b (z - s)) = 0) :
    Lam μ ν T₁ h₁ T₂ h₂ φ = 0 := by
  set K := tsupport φ
  set K' := cthickening δ₀ K
  have hK'c : IsCompact K' := hφc.isCompact.cthickening
  have hK'm : MeasurableSet K' := isClosed_cthickening.measurableSet
  have hKK' : K ⊆ K' := self_subset_cthickening K
  set M := ∫ a in T₁ ⁻¹' K', ‖h₁ a‖ ∂μ + ∫ b in T₂ ⁻¹' K', ‖h₂ b‖ ∂ν
  have hM0 : 0 ≤ M := add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)
  have hφ0 : ∀ z ∉ K', φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hKK' h)
  have hmain : ∀ ε > 0, ‖Lam μ ν T₁ h₁ T₂ h₂ φ‖ ≤ ε * M := by
    intro ε hε
    obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuous_iff.1
      (hφc.uniformContinuous_of_continuous hφ) ε hε
    set r := min (min η₀ δ) δ₀ / 2 with hr
    have hr0 : 0 < r := by positivity
    have hrη : r < η₀ := by
      have := min_le_left (min η₀ δ) δ₀; have := min_le_left η₀ δ; linarith
    have hrδ : r < δ := by
      have := min_le_left (min η₀ δ) δ₀; have := min_le_right η₀ δ; linarith
    have hrδ₀ : r ≤ δ₀ := by have := min_le_right (min η₀ δ) δ₀; linarith
    let b : ContDiffBump (0 : ℂ) := ⟨r / 2, r, by positivity, by linarith⟩
    have hbr : b.rOut = r := rfl
    set ψ := convolution (b.normed volume) φ (ContinuousLinearMap.lsmul ℝ ℝ) volume
    -- uniform approximation
    have happrox : ∀ z, ‖φ z - ψ z‖ ≤ ε := by
      intro z
      rw [← dist_eq_norm, dist_comm]
      refine ContDiffBump.dist_normed_convolution_le hφ.aestronglyMeasurable fun x hx => ?_
      rw [hbr, mem_ball] at hx
      exact (hδφ (hx.trans hrδ)).le
    have hψc : Continuous ψ :=
      b.hasCompactSupport_normed.continuous_convolution_left _ (b.contDiff_normed (n := 0)).continuous
        hφ.locallyIntegrable
    have hψ0 : ∀ z ∉ K', ψ z = 0 := by
      intro z hz
      by_contra hne
      have hmem := support_convolution_subset (𝕜 := ℝ)
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
        (f := b.normed volume) (g := φ) (μ := volume) (Function.mem_support.2 hne)
      rw [b.support_normed_eq] at hmem
      obtain ⟨t, ht, k, hk, rfl⟩ := Set.mem_add.1 hmem
      apply hz
      refine Metric.mem_cthickening_of_dist_le _ k δ₀ K (subset_tsupport _ hk) ?_
      rw [mem_ball, dist_zero_right, hbr] at ht
      rw [dist_eq_norm, add_sub_cancel_right]
      linarith
    have hdiff0 : ∀ z ∉ K', (fun z => φ z - ψ z) z = 0 := fun z hz => by
      simp [hφ0 z hz, hψ0 z hz]
    -- Λψ = 0
    have hK'b : ∀ s ∈ tsupport φ, ∀ z, ‖z - s‖ ≤ b.rOut → z ∈ K' := fun s hs z hz =>
      Metric.mem_cthickening_of_dist_le z s δ₀ K hs (by rw [dist_eq_norm]; linarith)
    obtain ⟨hi1, he1⟩ := pf_conv hT₁ hh₁ hφ hφc b hK'b hK'm hint₁
    obtain ⟨hi2, he2⟩ := pf_conv hT₂ hh₂ hφ hφc b hK'b hK'm hint₂
    have hΛψ : Lam μ ν T₁ h₁ T₂ h₂ ψ = 0 := by
      unfold Lam
      rw [he1, he2, ← integral_add hi1 hi2]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ K
      · have := hvan b (hbr ▸ hrη) s hs
        unfold Lam at this
        simp only [Pi.zero_apply]
        rw [← mul_add, this, mul_zero]
      · simp [image_eq_zero_of_notMem_tsupport hs]
    -- Λφ = Λ(φ - ψ)
    have hiφ1 := integrable_pf hT₁ hh₁ hφ hK'c hφ0 hint₁
    have hiψ1 := integrable_pf hT₁ hh₁ hψc hK'c hψ0 hint₁
    have hiφ2 := integrable_pf hT₂ hh₂ hφ hK'c hφ0 hint₂
    have hiψ2 := integrable_pf hT₂ hh₂ hψc hK'c hψ0 hint₂
    have hsplit : Lam μ ν T₁ h₁ T₂ h₂ φ = Lam μ ν T₁ h₁ T₂ h₂ (fun z => φ z - ψ z) := by
      have : Lam μ ν T₁ h₁ T₂ h₂ φ = Lam μ ν T₁ h₁ T₂ h₂ φ - Lam μ ν T₁ h₁ T₂ h₂ ψ := by
        rw [hΛψ, sub_zero]
      rw [this]
      unfold Lam
      rw [show (fun a => (φ (T₁ a) - ψ (T₁ a)) * h₁ a)
          = fun a => φ (T₁ a) * h₁ a - ψ (T₁ a) * h₁ a from funext fun a => sub_mul _ _ _,
        show (fun b => (φ (T₂ b) - ψ (T₂ b)) * h₂ b)
          = fun b => φ (T₂ b) * h₂ b - ψ (T₂ b) * h₂ b from funext fun b => sub_mul _ _ _,
        integral_sub hiφ1 hiψ1, integral_sub hiφ2 hiψ2]
      ring
    rw [hsplit]
    unfold Lam
    calc _ ≤ ‖∫ a, (φ (T₁ a) - ψ (T₁ a)) * h₁ a ∂μ‖ + ‖∫ b, (φ (T₂ b) - ψ (T₂ b)) * h₂ b ∂ν‖ :=
          norm_add_le _ _
      _ ≤ ε * ∫ a in T₁ ⁻¹' K', ‖h₁ a‖ ∂μ + ε * ∫ b in T₂ ⁻¹' K', ‖h₂ b‖ ∂ν :=
          add_le_add (norm_pf_le (φ := fun z => φ z - ψ z) hT₁ hK'c hdiff0 hint₁ happrox)
            (norm_pf_le (φ := fun z => φ z - ψ z) hT₂ hK'c hdiff0 hint₂ happrox)
      _ = ε * M := by ring
  by_contra hne
  have hc : 0 < ‖Lam μ ν T₁ h₁ T₂ h₂ φ‖ := norm_pos_iff.2 hne
  set c := ‖Lam μ ν T₁ h₁ T₂ h₂ φ‖
  have h1 := hmain (c / (M + 1)) (by positivity)
  have h2 : c / (M + 1) * M < c := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- One term of `Λ(∂̄χ(· - s₀))` in terms of the real derivative. -/
theorem dbar_combo {γ : Type*} [MeasurableSpace γ] {κ : Measure γ} {T h : γ → ℂ}
    {ξ : ℂ → ℂ} {s₀ : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hL : ∀ v, L v = -∫ a, fderiv ℝ ξ (T a - s₀) v * h a ∂κ)
    (hi1 : Integrable (fun a => fderiv ℝ ξ (T a - s₀) 1 * h a) κ)
    (hiI : Integrable (fun a => fderiv ℝ ξ (T a - s₀) Complex.I * h a) κ) :
    L 1 + Complex.I * L Complex.I = -2 * ∫ a, dbar ξ (T a - s₀) * h a ∂κ := by
  have : (fun a => dbar ξ (T a - s₀) * h a) = fun a =>
      (fderiv ℝ ξ (T a - s₀) 1 * h a + Complex.I * (fderiv ℝ ξ (T a - s₀) Complex.I * h a)) / 2 := by
    ext a; simp only [dbar]; ring
  rw [this, integral_div, integral_add hi1 (hiI.const_mul _), integral_const_mul, hL, hL]
  ring

/-- Holomorphy of `e(s) = Λ(χ(· - s))`. -/
theorem differentiableAt_lam_bump
    (hT₁ : Measurable T₁) (hh₁ : AEStronglyMeasurable h₁ μ)
    (hT₂ : Measurable T₂) (hh₂ : AEStronglyMeasurable h₂ ν) {V : Set ℂ}
    (hloc₁ : ∀ K, IsCompact K → K ⊆ V → IntegrableOn h₁ (T₁ ⁻¹' K) μ)
    (hloc₂ : ∀ K, IsCompact K → K ⊆ V → IntegrableOn h₂ (T₂ ⁻¹' K) ν)
    (hdbar : ∀ X : ℂ → ℂ, IsTestFn V X →
      ∫ a, dbar X (T₁ a) * h₁ a ∂μ + ∫ b, dbar X (T₂ b) * h₂ b ∂ν = 0)
    (b : ContDiffBump (0 : ℂ)) {s₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hV : closedBall s₀ (b.rOut + ε) ⊆ V) :
    DifferentiableAt ℂ (fun s => Lam μ ν T₁ h₁ T₂ h₂ (fun z => bumpC b (z - s))) s₀ := by
  have hξ : ContDiff ℝ 1 (bumpC b) := bumpC_contDiff b
  have hK := hloc₁ _ (isCompact_closedBall _ _) hV
  have hK2 := hloc₂ _ (isCompact_closedBall _ _) hV
  obtain ⟨L₁, hL₁, hL₁v⟩ := hasFDerivAt_pf hT₁ hh₁ hξ (bumpC_hasCompactSupport b)
    (bumpC_tsupport b) hε hK
  obtain ⟨L₂, hL₂, hL₂v⟩ := hasFDerivAt_pf hT₂ hh₂ hξ (bumpC_hasCompactSupport b)
    (bumpC_tsupport b) hε hK2
  refine differentiableAt_of_dbar_zero (L := L₁ + L₂) (hL₁.add hL₂) ?_
  -- integrability of the derivative terms
  have hdξ : Continuous (fderiv ℝ (bumpC b)) := hξ.continuous_fderiv one_ne_zero
  have hzero : ∀ v, ∀ z ∉ closedBall s₀ (b.rOut + ε), fderiv ℝ (bumpC b) (z - s₀) v = 0 := by
    intro v z hz
    have : fderiv ℝ (bumpC b) (z - s₀) = 0 := by
      by_contra hne
      have := bumpC_tsupport b (support_fderiv_subset ℝ hne)
      simp only [mem_closedBall, dist_zero_right] at this
      apply hz; rw [mem_closedBall, dist_eq_norm]; linarith
    simp [this]
  have hcont : ∀ v, Continuous (fun z => fderiv ℝ (bumpC b) (z - s₀) v) := fun v =>
    (hdξ.comp (continuous_id.sub continuous_const)).clm_apply continuous_const
  have hi : ∀ v, Integrable (fun a => fderiv ℝ (bumpC b) (T₁ a - s₀) v * h₁ a) μ := fun v =>
    integrable_pf hT₁ hh₁ (hcont v) (isCompact_closedBall _ _) (hzero v) hK
  have hi' : ∀ v, Integrable (fun a => fderiv ℝ (bumpC b) (T₂ a - s₀) v * h₂ a) ν := fun v =>
    integrable_pf hT₂ hh₂ (hcont v) (isCompact_closedBall _ _) (hzero v) hK2
  have e1 := dbar_combo hL₁v (hi 1) (hi Complex.I)
  have e2 := dbar_combo hL₂v (hi' 1) (hi' Complex.I)
  have hX := hdbar _ (isTestFn_bumpC_sub b s₀
    ((closedBall_subset_closedBall (by linarith)).trans hV))
  simp only [dbar_bumpC_sub] at hX
  simp only [ContinuousLinearMap.add_apply]
  linear_combination e1 + e2 + (-2) * hX

end Two

/-! ## Main theorem -/

/-- **C1c** (compare the paper, Lemma 5.2): a locally finite sum of two push-forward functionals on
a connected open `V ⊆ ℂ` which annihilates `∂̄ C_c^∞(V)` and vanishes on `C_c(V')`, `∅ ≠ V' ⊆ V`
open, vanishes on `C_c(V)`. -/
theorem dbar_closed_eq_zero
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν]
    {V V' : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) (hV' : IsOpen V') (hV'V : V' ⊆ V)
    (hV'ne : V'.Nonempty)
    {T₁ h₁ : α → ℂ} {T₂ h₂ : β → ℂ}
    (hT₁ : Measurable T₁) (hh₁ : AEStronglyMeasurable h₁ μ)
    (hT₂ : Measurable T₂) (hh₂ : AEStronglyMeasurable h₂ ν)
    (hloc₁ : ∀ K, IsCompact K → K ⊆ V → IntegrableOn h₁ (T₁ ⁻¹' K) μ)
    (hloc₂ : ∀ K, IsCompact K → K ⊆ V → IntegrableOn h₂ (T₂ ⁻¹' K) ν)
    (hdbar : ∀ X : ℂ → ℂ, IsTestFn V X →
      ∫ a, dbar X (T₁ a) * h₁ a ∂μ + ∫ b, dbar X (T₂ b) * h₂ b ∂ν = 0)
    (hzero : ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V' →
      ∫ a, φ (T₁ a) * h₁ a ∂μ + ∫ b, φ (T₂ b) * h₂ b ∂ν = 0) :
    ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ a, φ (T₁ a) * h₁ a ∂μ + ∫ b, φ (T₂ b) * h₂ b ∂ν = 0 := by
  set Λ := Lam μ ν T₁ h₁ T₂ h₂ with hΛ
  change ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V → Λ φ = 0
  let LocZero : ℂ → ℝ → Prop := fun p r => ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ →
    tsupport φ ⊆ ball p r → Λ φ = 0
  let W : Set ℂ := {p | p ∈ V ∧ ∃ r > 0, ball p r ⊆ V ∧ LocZero p r}
  have hWopen : IsOpen W := by
    refine Metric.isOpen_iff.2 fun p ⟨_, r, hr, hrV, hrZ⟩ => ⟨r, hr, fun q hq => ?_⟩
    have hq' : 0 < r - dist q p := by rw [mem_ball] at hq; linarith
    have hsub : ball q (r - dist q p) ⊆ ball p r := ball_subset_ball' (by linarith)
    exact ⟨hrV hq, r - dist q p, hq', hsub.trans hrV,
      fun φ h1 h2 h3 => hrZ φ h1 h2 (h3.trans hsub)⟩
  have hV'W : V' ⊆ W := by
    intro p hp
    obtain ⟨r, hr, hrV'⟩ := Metric.isOpen_iff.1 hV' p hp
    exact ⟨hV'V hp, r, hr, hrV'.trans hV'V,
      fun φ h1 h2 h3 => hzero φ h1 h2 (h3.trans hrV')⟩
  have hclosed : closure W ∩ V ⊆ W := by
    rintro p ⟨hpW, hpV⟩
    obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.1 hV p hpV
    set r := R / 4 with hr
    have hr0 : 0 < r := by positivity
    have h3r : closedBall p (3 * r) ⊆ V :=
      (closedBall_subset_ball (by linarith)).trans hRV
    obtain ⟨q, hqW, hpq⟩ := Metric.mem_closure_iff.1 hpW r hr0
    obtain ⟨-, rq, hrq, -, hqZ⟩ := hqW
    refine ⟨hpV, r, hr0, (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith))).trans h3r, ?_⟩
    intro φ hφ hφc hφs
    have hK2 : cthickening r (tsupport φ) ⊆ closedBall p (2 * r) := by
      refine (cthickening_subset_of_subset _ (hφs.trans ball_subset_closedBall)).trans ?_
      rw [cthickening_closedBall hr0.le hr0.le]
      exact closedBall_subset_closedBall (by linarith)
    have hK2V : cthickening r (tsupport φ) ⊆ V :=
      hK2.trans ((closedBall_subset_closedBall (by linarith)).trans h3r)
    have hK2c : IsCompact (cthickening r (tsupport φ)) := hφc.isCompact.cthickening
    refine lam_eq_zero_of_mollified hT₁ hh₁ hT₂ hh₂ hφ hφc hr0 (hloc₁ _ hK2c hK2V)
      (hloc₂ _ hK2c hK2V) (η₀ := min r (rq / 2)) (by positivity) ?_
    intro b hb s hs
    have hbr : b.rOut < r := hb.trans_le (min_le_left _ _)
    have hbq : b.rOut < rq / 2 := hb.trans_le (min_le_right _ _)
    set e := fun s => Λ (fun z => bumpC b (z - s))
    have hdiff : DifferentiableOn ℂ e (ball p (2 * r)) := by
      intro s₀ hs₀
      refine (differentiableAt_lam_bump hT₁ hh₁ hT₂ hh₂ hloc₁ hloc₂ hdbar b
        (ε := r - b.rOut) (by linarith) ?_).differentiableWithinAt
      refine (closedBall_subset_closedBall' ?_).trans h3r
      rw [mem_ball] at hs₀; linarith
    have hq : q ∈ ball p (2 * r) := by rw [mem_ball, dist_comm]; linarith
    have hev : e =ᶠ[𝓝 q] 0 := by
      filter_upwards [ball_mem_nhds q (half_pos hrq)] with s hs
      refine hqZ _ (bumpC_sub_continuous b s) (bumpC_sub_hasCompactSupport b s)
        ((tsupport_bumpC_sub b s).trans (closedBall_subset_ball' ?_))
      rw [mem_ball] at hs; linarith
    have := (hdiff.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hq hev
    have hs' : s ∈ ball p (2 * r) := by
      have := hφs hs; rw [mem_ball] at this ⊢; linarith
    exact this hs'
  have hVW : V ⊆ W := hVc.subset_of_closure_inter_subset hWopen
    (let ⟨p, hp⟩ := hV'ne; ⟨p, hV'V hp, hV'W hp⟩) hclosed
  -- global step
  intro φ hφ hφc hφV
  have hloc : ∀ p : tsupport φ, ∃ r, 0 < r ∧ LocZero p r := fun p =>
    let ⟨_, r, hr, _, hZ⟩ := hVW (hφV p.2); ⟨r, hr, hZ⟩
  choose rr hrr hZ using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun p : tsupport φ => ball (p : ℂ) (rr p))
    hφc.isCompact (fun _ => isOpen_ball)
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (hrr _)⟩)
  obtain ⟨δ₀, hδ₀, hδ₀V⟩ := hφc.isCompact.exists_cthickening_subset_open hV hφV
  have hc : IsCompact (cthickening δ₀ (tsupport φ)) := hφc.isCompact.cthickening
  refine lam_eq_zero_of_mollified hT₁ hh₁ hT₂ hh₂ hφ hφc hδ₀ (hloc₁ _ hc hδ₀V)
    (hloc₂ _ hc hδ₀V) hδ ?_
  intro b hb s hs
  obtain ⟨i, hi⟩ := hleb s hs
  exact hZ i _ (bumpC_sub_continuous b s) (bumpC_sub_hasCompactSupport b s)
    ((tsupport_bumpC_sub b s).trans ((closedBall_subset_ball hb).trans hi))

end Problem26

end
