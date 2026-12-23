module

public import Problem26.ThmZ.Statement
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Monomials `∏ yᵢ^{cᵢ}` on the open unit cube

Integrability and integrals of real-power monomials on the cube; integrability of
`mono c · K` with `|K| ≥ κ > 0` forces every `cᵢ > -1`; continuous extensions of SA functions
from the open cube to the closed cube are SA.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo

variable {N : ℕ}

/-- Real-power monomial. -/
def mono (c : Fin N → ℝ) (y : BoxSpace N) : ℝ := ∏ i, y i ^ c i

lemma volume_restrict_box :
    (volume : Measure (BoxSpace N)).restrict box =
      Measure.pi (fun _ => (volume : Measure ℝ).restrict (Ioo 0 1)) := by
  rw [volume_pi, box, Measure.restrict_pi_pi]

lemma measurable_mono (c : Fin N → ℝ) : Measurable (mono c) := by
  unfold mono
  exact Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const (c i)

lemma mono_pos (c : Fin N → ℝ) {y : BoxSpace N} (hy : y ∈ box) : 0 < mono c y :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (box_pos hy i) _

lemma continuousOn_mono (c : Fin N → ℝ) : ContinuousOn (mono c) box := by
  unfold mono
  refine continuousOn_finsetProd _ fun i _ => ?_
  exact ((continuous_apply i).continuousOn).rpow_const fun y hy => .inl (box_pos hy i).ne'

lemma integrableOn_Ioo_rpow {c : ℝ} (hc : -1 < c) :
    IntegrableOn (fun x : ℝ => x ^ c) (Ioo 0 1) := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr hc

lemma integral_Ioo_rpow {c : ℝ} (hc : -1 < c) : ∫ x in Ioo (0:ℝ) 1, x ^ c = (c + 1)⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (.inl hc)]
  have : c + 1 ≠ 0 := by linarith
  simp [Real.zero_rpow this, div_eq_inv_mul]

lemma integrableOn_mono {c : Fin N → ℝ} (hc : ∀ i, -1 < c i) : IntegrableOn (mono c) box := by
  rw [IntegrableOn, volume_restrict_box]
  exact Integrable.fintype_prod (f := fun i (x : ℝ) => x ^ c i)
    fun i => integrableOn_Ioo_rpow (hc i)

lemma integral_mono {c : Fin N → ℝ} (hc : ∀ i, -1 < c i) :
    ∫ y in box, mono c y = ∏ i, (c i + 1)⁻¹ := by
  rw [volume_restrict_box]
  unfold mono
  rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => x ^ c i)]
  exact Finset.prod_congr rfl fun i _ => integral_Ioo_rpow (hc i)

lemma mono_le_mono {c d : Fin N → ℝ} (h : ∀ i, d i ≤ c i) {y : BoxSpace N} (hy : y ∈ box) :
    mono c y ≤ mono d y := by
  unfold mono
  refine Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos (box_pos hy i) _).le)
    fun i _ => ?_
  exact Real.rpow_le_rpow_of_exponent_ge (box_pos hy i) (mem_box.mp hy i).2.le (h i)

/-- Integrability of a monomial times a function bounded away from `0` forces exponents `> -1`. -/
lemma neg_one_lt_of_integrableOn {c : Fin N → ℝ} {K : BoxSpace N → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hK : ∀ y ∈ box, κ ≤ |K y|) (hi : IntegrableOn (fun y => mono c y * K y) box)
    (i : Fin N) : -1 < c i := by
  classical
  -- the monomial itself is integrable on the cube
  have hm : IntegrableOn (mono c) box := by
    refine Integrable.mono' (hi.norm.div_const κ) (measurable_mono c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem open_box.measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (mono_pos c hy), le_div_iff₀ hκ, norm_mul,
      Real.norm_eq_abs, abs_of_pos (mono_pos c hy)]
    exact mul_le_mul_of_nonneg_left (hK y hy) (mono_pos c hy).le
  -- restrict to a sub-box where the other coordinates lie in `(1/2, 1)`
  let I : Fin N → Set ℝ := fun j => if j = i then Ioo 0 1 else Ioo (1/2) 1
  let A : Set (BoxSpace N) := univ.pi I
  have hA : A ⊆ box := by
    intro y hy
    rw [mem_box]
    intro j
    have := hy j (mem_univ _)
    by_cases hj : j = i
    · simpa [I, hj] using this
    · simp only [I, hj, ite_false, mem_Ioo] at this
      exact ⟨by linarith [this.1], this.2⟩
  let m : ℝ := ∏ j ∈ Finset.univ.erase i, min 1 ((1/2 : ℝ) ^ c j)
  have hm0 : 0 < m := Finset.prod_pos fun j _ =>
    lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hlow : ∀ y ∈ A, m * y i ^ c i ≤ mono c y := by
    intro y hy
    have hyb := hA hy
    unfold mono
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos (box_pos hyb i) _).le
    refine Finset.prod_le_prod₀ (fun j _ => (lt_min one_pos
      (Real.rpow_pos_of_pos (by norm_num) _)).le) fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hyj := hy j (mem_univ _)
    simp only [I, hji, ite_false, mem_Ioo] at hyj
    rcases le_or_gt 0 (c j) with h | h
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) hyj.1.le h)
    · exact (min_le_left _ _).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hyj.1]) hyj.2.le h.le)
  have hpow : IntegrableOn (fun y : BoxSpace N => y i ^ c i) A := by
    refine Integrable.mono' ((hm.mono_set hA).div_const m)
      ((measurable_pi_apply i).pow_const (c i)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun j => by
      by_cases hj : j = i <;> simp [I, hj, measurableSet_Ioo])] with y hy
    have hyb := hA hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (box_pos hyb i) _), le_div_iff₀ hm0,
      mul_comm]
    exact hlow y hy
  -- push forward along the `i`-th coordinate
  have hrest : (volume : Measure (BoxSpace N)).restrict A =
      Measure.pi (fun j => (volume : Measure ℝ).restrict (I j)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [IntegrableOn, hrest] at hpow
  have hmap := Measure.pi_map_eval (fun j => (volume : Measure ℝ).restrict (I j)) i
  have h1 : Integrable (fun x : ℝ => x ^ c i)
      ((Measure.pi fun j => (volume : Measure ℝ).restrict (I j)).map (Function.eval i)) := by
    rw [integrable_map_measure]
    · exact hpow
    · exact (Measurable.pow_const measurable_id _).aestronglyMeasurable
    · exact (measurable_pi_apply i).aemeasurable
  rw [hmap] at h1
  have hc0 : (∏ j ∈ Finset.univ.erase i, (volume.restrict (I j)) univ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [I, hji, ite_false]
    simp only [ne_eq, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    norm_num
  have hct : (∏ j ∈ Finset.univ.erase i, (volume.restrict (I j)) univ) ≠ ⊤ := by
    refine ENNReal.prod_ne_top fun j _ => ?_
    by_cases hj : j = i <;> simp [I, hj]
  rw [integrable_smul_measure hc0 hct] at h1
  have hIi : I i = Ioo 0 1 := by simp [I]
  rw [hIi] at h1
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp h1

open Classical in
/-- The continuous extension to the closed cube of an SA function on the open cube is SA. -/
lemma sa_tile_ext {f F : BoxSpace N → ℝ} (hf : ContinuousOn f tile) (hF : SA ∅ F)
    (hEq : EqOn f F box) : SA ∅ (fun p => if p ∈ tile then f p else 0) := by
  classical
  refine SA.of_iff (fun p r => (p ∈ tile ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ q, q ∈ box → dist q p < δ → |F q - r| < ε) ∨ (p ∉ tile ∧ r = 0)) ?_ ?_
  · simp only [tile, box, mem_univ_pi, mem_Icc, mem_Ioo]
    sadef
  · intro p r
    by_cases hp : p ∈ tile
    · simp only [hp, ite_true, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro rfl ε hε
        obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hf p hp) ε hε
        refine ⟨δ, hδ, fun q hq hd => ?_⟩
        rw [← hEq hq]
        exact h (box_tile hq) hd
      · intro h
        by_contra hne
        have hε : 0 < |f p - r| / 2 := by
          have := abs_pos.mpr (sub_ne_zero.mpr hne)
          linarith
        obtain ⟨δ, hδ, h⟩ := h _ hε
        obtain ⟨δ', hδ', h'⟩ := Metric.continuousWithinAt_iff.mp (hf p hp) _ hε
        have hcl : p ∈ closure (box : Set (BoxSpace N)) := by rwa [closure_box]
        obtain ⟨q, hq, hqd⟩ := Metric.mem_closure_iff.mp hcl (min δ δ') (lt_min hδ hδ')
        rw [dist_comm] at hqd
        have h1 := h q hq (hqd.trans_le (min_le_left _ _))
        have h2 := h' (box_tile hq) (hqd.trans_le (min_le_right _ _))
        rw [← hEq hq] at h1
        rw [Real.dist_eq] at h2
        have := abs_sub_le (f p) (f q) r
        rw [abs_sub_comm] at h2
        linarith
    · simp [hp, eq_comm]

end Problem26.ThmZ
