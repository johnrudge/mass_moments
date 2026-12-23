module

public import Problem26.S4.Face
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# S4: tame maps (a finite chart decomposition with `C²` closed-tile pull-backs; paper, Section 11.2)

`TameData Φ`: finitely many `C¹` charts `τ_k` of the open cube (injective, non-zero Jacobian,
disjoint images of full measure) with `Φ ∘ τ_k = ψ_k` on the open cube, `ψ_k` of class `C²` on the
closed cube. `Rect.complete` produces this for continuous `SA ∅` maps (file `SATame`).
Consequences: chart transfer of `J` and `Tint`, finite mass, a.e. differentiability, the order-0
bound for `∫ Tint Φ a c`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace Problem26.S4

variable {d n N : ℕ}

structure TameData (Φ : (Fin d → ℝ) → (Fin N → ℝ)) where
  ι : Type
  [fin : Fintype ι]
  τ : ι → (Fin d → ℝ) → (Fin d → ℝ)
  ψ : ι → (Fin d → ℝ) → (Fin N → ℝ)
  smooth : ∀ k, ContDiffOn ℝ 1 (τ k) (OCube d)
  inj : ∀ k, InjOn (τ k) (OCube d)
  maps : ∀ k, MapsTo (τ k) (OCube d) (OCube d)
  det_ne : ∀ k, ∀ y ∈ OCube d, (fderiv ℝ (τ k) y).det ≠ 0
  disj : Pairwise (Function.onFun Disjoint fun k => τ k '' OCube d)
  null : volume (OCube d \ ⋃ k, τ k '' OCube d) = 0
  ψsmooth : ∀ k, ContDiffOn ℝ 2 (ψ k) (Cube d)
  eq : ∀ k, EqOn (Φ ∘ τ k) (ψ k) (OCube d)

attribute [instance] TameData.fin

/-- Tame: continuous on the closed cube, with a chart decomposition. -/
def Tame (Φ : (Fin d → ℝ) → (Fin N → ℝ)) : Prop :=
  ContinuousOn Φ (Cube d) ∧ Nonempty (TameData Φ)

/-- Projection `w ↦ w ∘ c`. -/
def projc (c : Fin d → Fin N) : (Fin N → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℝ c)

lemma J_eq_det (Φ : (Fin d → ℝ) → (Fin N → ℝ)) (c : Fin d → Fin N) (u : Fin d → ℝ) :
    J Φ c u = ((projc c).comp (fderiv ℝ Φ u)).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← Matrix.det_transpose, J]
  congr 1
lemma measurable_J (Φ : (Fin d → ℝ) → (Fin N → ℝ)) (c : Fin d → Fin N) : Measurable (J Φ c) := by
  have : Measurable fun u => fun j : Fin d => fderiv ℝ Φ u (Pi.single j 1) :=
    Measurable.of_eval fun j => measurable_fderiv_apply_const ℝ Φ _
  exact (map_continuous (detForm c)).measurable.comp this

lemma cube_eq_closure (d : ℕ) : Cube d = closure (OCube d) := by
  rw [closure_pi_set]
  simp [closure_Ioo, Set.pi_univ_Icc]
  rfl

lemma isPreconnected_oCube (d : ℕ) : IsPreconnected (OCube d) :=
  (convex_pi fun _ _ => convex_Ioo 0 1).isPreconnected

lemma cube_compl_null (d : ℕ) : volume (Cube d \ OCube d) = 0 :=
  (ae_eq_set.mp (oCube_ae_eq d)).2

/-- `J` of a `C²`-on-the-cube map is bounded on the open cube. -/
lemma J_bdd_of_contDiffOn {ψ : (Fin d → ℝ) → (Fin N → ℝ)} (hψ : ContDiffOn ℝ 2 ψ (Cube d))
    (c : Fin d → Fin N) : ∃ K, ∀ y ∈ OCube d, ‖J ψ c y‖ ≤ K := by
  have hD := hψ.continuousOn_fderivWithin (uniqueDiffOn_cube _) (by norm_num)
  obtain ⟨K, hK⟩ := (isCompact_cube d).exists_bound_of_continuousOn hD
  refine ⟨‖detForm c‖ * (max K 0) ^ d, fun y hy => ?_⟩
  rw [J_eq_detForm]
  refine ((detForm c).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ∏ j : Fin d, ‖fderiv ℝ ψ y (Pi.single j 1)‖ ≤ ∏ _j : Fin d, max K 0 := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
        refine ((fderiv ℝ ψ y).le_opNorm _).trans ?_
        rw [Pi.norm_single, norm_one, mul_one, ← fderivWithin_of_mem_nhds (cube_mem_nhds hy)]
        exact (hK _ (oCube_subset _ hy)).trans (le_max_left _ _)
    _ = (max K 0) ^ d := by simp

namespace TameData

variable {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (D : TameData Φ)

lemma hasFDerivWithinAt_τ (k : D.ι) :
    ∀ y ∈ OCube d, HasFDerivWithinAt (D.τ k) (fderiv ℝ (D.τ k) y) (OCube d) y := fun y hy =>
  (((D.smooth k).contDiffAt ((isOpen_oCube d).mem_nhds hy)).differentiableAt
    (by norm_num)).hasFDerivAt.hasFDerivWithinAt

lemma measurableSet_image (k : D.ι) : MeasurableSet (D.τ k '' OCube d) :=
  measurable_image_of_fderivWithin (isOpen_oCube d).measurableSet (D.hasFDerivWithinAt_τ k)
    (D.inj k)

/-- `Φ` is differentiable on the chart images, and the chain rule holds. -/
lemma diff (k : D.ι) {y : Fin d → ℝ} (hy : y ∈ OCube d) :
    DifferentiableAt ℝ Φ (D.τ k y) ∧
      fderiv ℝ (D.ψ k) y = (fderiv ℝ Φ (D.τ k y)).comp (fderiv ℝ (D.τ k) y) := by
  have hτ : ContDiffAt ℝ 1 (D.τ k) y := (D.smooth k).contDiffAt ((isOpen_oCube d).mem_nhds hy)
  set e := ((fderiv ℝ (D.τ k) y).toLinearMap.equivOfDetNeZero (D.det_ne k y hy)).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt (D.τ k) (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) y :=
    ContDiffAt.hasStrictFDerivAt hτ (by norm_num)
  set g := HasStrictFDerivAt.localInverse (D.τ k) e y hs
  have hψy : DifferentiableAt ℝ (D.ψ k) y :=
    ((D.ψsmooth k).contDiffAt (cube_mem_nhds hy)).differentiableAt (by norm_num)
  have hgy : g (D.τ k y) = y := HasStrictFDerivAt.localInverse_apply_image hs
  have hev : Φ =ᶠ[𝓝 (D.τ k y)] D.ψ k ∘ g := by
    have h1 : ∀ᶠ z in 𝓝 (D.τ k y), g z ∈ OCube d :=
      (HasStrictFDerivAt.localInverse_continuousAt hs).preimage_mem_nhds (by
        have h' : HasStrictFDerivAt.localInverse (D.τ k) e y hs (D.τ k y) = y := hgy
        rw [h']; exact (isOpen_oCube d).mem_nhds hy)
    filter_upwards [h1, HasStrictFDerivAt.eventually_right_inverse hs] with z hz1 hz2
    have := D.eq k hz1
    simp only [Function.comp_apply] at this ⊢
    rw [← this, hz2]
  have hΦ : DifferentiableAt ℝ Φ (D.τ k y) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (hgy ▸ hψy).comp _ (HasStrictFDerivAt.to_localInverse hs).differentiableAt
  refine ⟨hΦ, ?_⟩
  have hev2 : D.ψ k =ᶠ[𝓝 y] Φ ∘ D.τ k := by
    filter_upwards [(isOpen_oCube d).mem_nhds hy] with z hz using (D.eq k hz).symm
  rw [hev2.fderiv_eq, fderiv_comp y hΦ (hτ.differentiableAt (by norm_num))]

lemma J_chart (k : D.ι) (c : Fin d → Fin N) {y : Fin d → ℝ} (hy : y ∈ OCube d) :
    J (D.ψ k) c y = J Φ c (D.τ k y) * (fderiv ℝ (D.τ k) y).det := by
  rw [J_eq_det, J_eq_det, (D.diff k hy).2, ← ContinuousLinearMap.comp_assoc]
  exact LinearMap.det_comp _ _

lemma sign (k : D.ι) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y ∈ OCube d, |(fderiv ℝ (D.τ k) y).det| = s * (fderiv ℝ (D.τ k) y).det := by
  have hc : ContinuousOn (fun y => (fderiv ℝ (D.τ k) y).det) (OCube d) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((D.smooth k).continuousOn_fderiv_of_isOpen (isOpen_oCube d) le_rfl)
  have ivt : ∀ y₁ ∈ OCube d, ∀ y₂ ∈ OCube d, 0 < (fderiv ℝ (D.τ k) y₁).det →
      (fderiv ℝ (D.τ k) y₂).det < 0 → False := by
    intro y₁ h₁ y₂ h₂ hp hn
    obtain ⟨z, hz, hz0⟩ := (isPreconnected_oCube d).intermediate_value h₂ h₁ hc ⟨hn.le, hp.le⟩
    exact D.det_ne k z hz hz0
  by_cases h : ∃ y ∈ OCube d, 0 < (fderiv ℝ (D.τ k) y).det
  · obtain ⟨y₁, h₁, hp⟩ := h
    refine ⟨1, .inl rfl, fun y hy => ?_⟩
    rw [one_mul, abs_of_nonneg]
    by_contra hneg
    exact ivt y₁ h₁ y hy hp (lt_of_not_ge hneg)
  · push Not at h
    refine ⟨-1, .inr rfl, fun y hy => ?_⟩
    rw [abs_of_nonpos (h y hy)]
    ring

/-- The cube is a.e. the disjoint union of the chart images. -/
lemma cube_ae_eq : Cube d =ᵐ[volume] ⋃ k, D.τ k '' OCube d := by
  have hsub : (⋃ k, D.τ k '' OCube d) ⊆ Cube d :=
    iUnion_subset fun k => ((D.maps k).image_subset).trans (oCube_subset d)
  rw [ae_eq_set, sdiff_eq_empty.mpr hsub, measure_empty]
  refine ⟨measure_mono_null ?_ (measure_union_null (cube_compl_null d) D.null), rfl⟩
  intro x hx
  by_cases h : x ∈ OCube d
  · exact .inr ⟨h, hx.2⟩
  · exact .inl ⟨hx.1, h⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma integrableOn_iff (f : (Fin d → ℝ) → F) :
    IntegrableOn f (Cube d) ↔
      ∀ k, IntegrableOn (fun y => |(fderiv ℝ (D.τ k) y).det| • f (D.τ k y)) (OCube d) := by
  rw [integrableOn_congr_set_ae D.cube_ae_eq, integrableOn_finite_iUnion]
  exact forall_congr' fun k => integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (isOpen_oCube d).measurableSet (D.hasFDerivWithinAt_τ k) (D.inj k) f

lemma integral_eq [CompleteSpace F] {f : (Fin d → ℝ) → F} (hf : IntegrableOn f (Cube d)) :
    ∫ u in Cube d, f u = ∑ k, ∫ y in OCube d, |(fderiv ℝ (D.τ k) y).det| • f (D.τ k y) := by
  have hU : IntegrableOn f (⋃ k, D.τ k '' OCube d) := (integrableOn_congr_set_ae D.cube_ae_eq).mp hf
  rw [setIntegral_congr_set D.cube_ae_eq, integral_iUnion_fintype D.measurableSet_image D.disj
    (fun k => hU.mono_set (subset_iUnion (fun k => D.τ k '' OCube d) k))]
  exact Finset.sum_congr rfl fun k _ => integral_image_eq_integral_abs_det_fderiv_smul volume
    (isOpen_oCube d).measurableSet (D.hasFDerivWithinAt_τ k) (D.inj k) f

/-- `Φ` is differentiable at a.e. point of the cube. -/
lemma ae_diff (D : TameData Φ) : ∀ᵐ u ∂(volume.restrict (Cube d)), DifferentiableAt ℝ Φ u := by
  have h1 : ∀ᵐ u ∂(volume.restrict (Cube d)), u ∈ ⋃ k, D.τ k '' OCube d := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have := (ae_eq_set.mp D.cube_ae_eq).1
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) this
    simp only [Set.mem_ofPred_eq, not_imp] at hx
    exact hx
  filter_upwards [h1] with u hu
  obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.mp hu
  exact (D.diff k hy).1

/-- **Finite mass**: `J Φ c` is integrable on the cube. -/
lemma integrableOn_J (D : TameData Φ) (c : Fin d → Fin N) : IntegrableOn (J Φ c) (Cube d) := by
  rw [D.integrableOn_iff]
  intro k
  obtain ⟨s, hs, hs'⟩ := D.sign k
  obtain ⟨K, hK⟩ := J_bdd_of_contDiffOn (D.ψsmooth k) c
  have heq : EqOn (fun y => s * J (D.ψ k) c y)
      (fun y => |(fderiv ℝ (D.τ k) y).det| • J Φ c (D.τ k y)) (OCube d) := by
    intro y hy
    simp only [smul_eq_mul, hs' y hy, D.J_chart k c hy]
    ring
  refine IntegrableOn.congr_fun ?_ heq (isOpen_oCube d).measurableSet
  refine IntegrableOn.of_bound ((measure_mono (oCube_subset d)).trans_lt (isCompact_cube d).measure_lt_top)
    ((measurable_J _ c).const_mul s).aestronglyMeasurable (|s| * K) ?_
  rw [ae_restrict_iff' (isOpen_oCube d).measurableSet]
  refine Eventually.of_forall fun y hy => ?_
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hK y hy) (abs_nonneg _)

end TameData

end Problem26.S4
