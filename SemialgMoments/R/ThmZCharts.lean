module

public import Problem26.ThmZ.Charts
public import SemialgMoments.R.Base
public import SemialgMoments.R.RectCylinder

/-! Real-parameter version (`SA univ` in place of `SA ∅`, real in place of rational or algebraic
coefficients) of the relevant part of `Problem26.ThmZ.Charts`. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.R.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo
open_orig OAI.NumberTheory.Transcendence.Rect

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
  have hτ : ∀ k, SA Set.univ (τ k) := fun k => (h.chart k).sa
  have hsa : SA Set.univ (fun x => x ∈ box \ ⋃ k, τ k '' box) := by
    simp only [Set.mem_sdiff, mem_iUnion, mem_image, box, mem_univ_pi, mem_Ioo]
    sadef
  exact (qf_univ hsa).volume_zero_of_interior_empty Function.injective_id
    (interior_compl_images_empty h)

lemma chart_hasFDerivWithinAt {τ : MapBox N} (h : Chart τ) :
    ∀ x ∈ (box : Set (BoxSpace N)), HasFDerivWithinAt τ (fderiv ℝ τ x) box x :=
  fun _ hx => (h.deriv hx).hasFDerivAt.hasFDerivWithinAt

lemma chart_integrableOn_image {τ : MapBox N} (h : Chart τ) (f : BoxSpace N → ℝ) :
    IntegrableOn f (τ '' box) ↔ IntegrableOn (fun y => |jac τ y| * f (τ y)) box := by
  simpa [smul_eq_mul, jac] using integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    open_box.measurableSet (chart_hasFDerivWithinAt h) h.inj (g := f)

lemma cover_integrableOn_chart {ι : Type} {τ : ι → MapBox N} (h : Cover box τ)
    {f : BoxSpace N → ℝ} (hf : IntegrableOn f box) (k : ι) :
    IntegrableOn (fun y => |jac (τ k) y| * f (τ k y)) box :=
  (chart_integrableOn_image (h.chart k) f).mp (hf.mono_set ((h.maps k).image_subset))

end SemialgMoments.R.ThmZ
