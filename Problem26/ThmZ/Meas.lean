module

public import Problem26.ThmZ.Statement

/-!
# Measurability of SA functions; integrability for `w ≥ w₀` from `w₀`
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo

lemma sa_measurable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : SA ∅ f) : Measurable f := by
  refine measurable_of_Ioi fun x => ?_
  have h : SA {x} (fun y => x < f y) := SA.lt (SA.of_mem (mem_singleton x)) hf.of_empty
  exact h.qf.measurableSet

lemma sa_measurable_complex {n : ℕ} {g : (Fin n → ℝ) → ℂ} (hg : SA ∅ g) : Measurable g := by
  have hre := sa_measurable (SA.re hg)
  have him := sa_measurable (SA.im hg)
  have h : g = fun u => ((g u).re : ℂ) + ((g u).im : ℂ) * Complex.I := by
    funext u; exact (Complex.re_add_im _).symm
  rw [h]
  exact (Complex.measurable_ofReal.comp hre).add
    ((Complex.measurable_ofReal.comp him).mul measurable_const)

lemma sa_measurable_vec {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)} (hf : SA ∅ f) :
    Measurable f :=
  Measurable.of_eval fun i => sa_measurable ((SA.self.app i).comp hf)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma rpow_split {t w₀ w : ℝ} (ht : 0 ≤ t) (hw₀ : 0 < w₀) (hw : w₀ ≤ w) :
    t ^ w = t ^ w₀ * t ^ (w - w₀) := by
  rw [← Real.rpow_add' ht (by linarith)]
  ring_nf

lemma rpow_sub_le {t C w₀ w : ℝ} (ht : 0 ≤ t) (htC : t ≤ C) (hw : w₀ ≤ w) :
    t ^ (w - w₀) ≤ max 1 C ^ (w - w₀) :=
  Real.rpow_le_rpow ht (htC.trans (le_max_right _ _)) (by linarith)

lemma integrableOn_rpow_mono {s : Set X} (hs : MeasurableSet s) {t g : X → ℝ} {C : ℝ}
    (ht : Measurable t) (htC : ∀ y ∈ s, 0 ≤ t y ∧ t y ≤ C) {w₀ w : ℝ} (hw₀ : 0 < w₀)
    (hw : w₀ ≤ w) (hi : IntegrableOn (fun y => t y ^ w₀ * g y) s μ) :
    IntegrableOn (fun y => t y ^ w * g y) s μ := by
  have h := Integrable.mul_bdd (c := max 1 C ^ (w - w₀)) hi
    (ht.pow_const (w - w₀)).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hs] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (htC y hy).1 _)]
      exact rpow_sub_le (htC y hy).1 (htC y hy).2 hw)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem hs] with y hy
  rw [rpow_split (htC y hy).1 hw₀ hw]
  ring

lemma integrable_rpow_mono_complex {t : X → ℝ} {g : X → ℂ} {C : ℝ}
    (ht : Measurable t) (hg : AEStronglyMeasurable g μ) (htC : ∀ y, 0 ≤ t y ∧ t y ≤ C)
    {w₀ w : ℝ} (hw₀ : 0 < w₀) (hw : w₀ ≤ w) (hi : Integrable (fun y => t y ^ w₀ * ‖g y‖) μ) :
    Integrable (fun y => ((t y ^ w : ℝ) : ℂ) * g y) μ := by
  refine Integrable.mono' (hi.const_mul (max 1 C ^ (w - w₀)))
    ((Complex.measurable_ofReal.comp (ht.pow_const w)).aestronglyMeasurable.mul hg) ?_
  refine Eventually.of_forall fun y => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (htC y).1 _), rpow_split (htC y).1 hw₀ hw]
  have h1 := rpow_sub_le (htC y).1 (htC y).2 hw
  have h2 : 0 ≤ t y ^ w₀ * ‖g y‖ := mul_nonneg (Real.rpow_nonneg (htC y).1 _) (norm_nonneg _)
  nlinarith [Real.rpow_nonneg (htC y).1 (w - w₀)]

end Problem26.ThmZ
