module

public import Problem26.ThmZ.Statement
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Integration over a rectilinearising cover

For a `Rect.Cover box τ` (finite, from `Rect.complete`): the complement of the chart images in
the cube is a semialgebraic set with empty interior, hence null; so
`∫_box f = Σ_k ∫_box |jac τ_k| · f ∘ τ_k` for `f` integrable on the cube.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo

variable {N : ℕ}

lemma interior_compl_images_empty {ι : Type} {τ : ι → MapBox N} (h : Cover box τ) :
    interior (box \ ⋃ k, τ k '' box) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hxb : x ∈ box := (interior_subset hx).1
  have hcl := h.dense hxb
  rw [mem_closure_iff] at hcl
  obtain ⟨y, hyU, hyI⟩ := hcl _ isOpen_interior hx
  exact (interior_subset hyU).2 hyI

lemma null_compl_images {ι : Type} [Finite ι] {τ : ι → MapBox N} (h : Cover box τ) :
    volume (box \ ⋃ k, τ k '' box) = 0 := by
  have hτ : ∀ k, SA ∅ (τ k) := fun k => (h.chart k).sa
  have hsa : SA ∅ (fun x => x ∈ box \ ⋃ k, τ k '' box) := by
    simp only [Set.mem_sdiff, mem_iUnion, mem_image, box, mem_univ_pi, mem_Ioo]
    sadef
  exact (hsa.qf_empty (Int.castRingHom ℝ)).volume_zero_of_interior_empty Int.cast_injective
    (interior_compl_images_empty h)

lemma chart_hasFDerivWithinAt {τ : MapBox N} (h : Chart τ) :
    ∀ x ∈ (box : Set (BoxSpace N)), HasFDerivWithinAt τ (fderiv ℝ τ x) box x :=
  fun _ hx => (h.deriv hx).hasFDerivAt.hasFDerivWithinAt

lemma chart_integral_image {τ : MapBox N} (h : Chart τ) (f : BoxSpace N → ℝ) :
    ∫ x in τ '' box, f x = ∫ y in box, |jac τ y| * f (τ y) :=
  integral_image_eq_integral_abs_det_fderiv_smul volume open_box.measurableSet
    (chart_hasFDerivWithinAt h) h.inj f

lemma chart_integrableOn_image {τ : MapBox N} (h : Chart τ) (f : BoxSpace N → ℝ) :
    IntegrableOn f (τ '' box) ↔ IntegrableOn (fun y => |jac τ y| * f (τ y)) box := by
  simpa [smul_eq_mul, jac] using integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    open_box.measurableSet (chart_hasFDerivWithinAt h) h.inj (g := f)

lemma cover_integral_eq_sum {ι : Type} [Fintype ι] {τ : ι → MapBox N} (h : Cover box τ)
    {f : BoxSpace N → ℝ} (hf : IntegrableOn f box) :
    ∫ x in box, f x = ∑ k, ∫ y in box, |jac (τ k) y| * f (τ k y) := by
  have hsub : (⋃ k, τ k '' box) ⊆ box := iUnion_subset fun k => (h.maps k).image_subset
  have hae : (box : Set (BoxSpace N)) =ᵐ[volume] ⋃ k, τ k '' box := by
    rw [ae_eq_set]
    refine ⟨null_compl_images h, ?_⟩
    rw [sdiff_eq_empty.mpr hsub, measure_empty]
  rw [setIntegral_congr_set hae, integral_iUnion_fintype
    (fun k => (h.chart k).open_image.measurableSet) h.disjoint
    (fun k => hf.mono_set ((h.maps k).image_subset))]
  exact Finset.sum_congr rfl fun k _ => chart_integral_image (h.chart k) f

lemma cover_integrableOn_chart {ι : Type} {τ : ι → MapBox N} (h : Cover box τ)
    {f : BoxSpace N → ℝ} (hf : IntegrableOn f box) (k : ι) :
    IntegrableOn (fun y => |jac (τ k) y| * f (τ k y)) box :=
  (chart_integrableOn_image (h.chart k) f).mp (hf.mono_set ((h.maps k).image_subset))

end Problem26.ThmZ
