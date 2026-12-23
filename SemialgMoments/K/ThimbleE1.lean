module

public import Problem26.Thimble.E1
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThimbleClaims
public import SemialgMoments.K.ThmZWorld
public import SemialgMoments.K.ThmZCharts
public import SemialgMoments.K.RectCylinder
public import SemialgMoments.K.ThmZJacSA

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.Thimble.E1`. -/

open MeasureTheory Set Filter Topology
open OAI.NumberTheory.Transcendence Geo
open_orig OAI.NumberTheory.Transcendence.Rect Problem26.ThmZ

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.TameMassProof Problem26
namespace SemialgMoments.K.TameMassProof

variable {N : ℕ}

/-- **One chart.** -/
lemma chart_tame {T H : BoxSpace N → ℝ} {ρ : ℝ} (hT : Ready T) (hH : Ready H)
    (hT0 : ∀ y ∈ box, 0 ≤ T y) (hTb : ∀ y ∈ box, H y ≠ 0 → T y ≤ ρ)
    (hmass : ∀ r : ℝ, 0 < r → IntegrableOn (fun y => if r ≤ T y then H y else 0) box) :
    ∃ W : ℝ, 2 ≤ W ∧ ∀ w, W ≤ w → IntegrableOn (fun y => T y ^ (w - 1) * H y) box := by
  rcases hH with hH0 | ⟨b, v, hv, hvn, hHv⟩
  · refine ⟨2, le_rfl, fun w _ => ?_⟩
    exact (integrableOn_zero (μ := volume) (s := (box : Set (BoxSpace N)))).congr_fun
      (fun y hy => by simp [hH0 y hy]) open_box.measurableSet
  rcases hT with hT0' | ⟨a, u, hu, hun, hTu⟩
  · refine ⟨2, le_rfl, fun w hw => ?_⟩
    exact (integrableOn_zero (μ := volume) (s := (box : Set (BoxSpace N)))).congr_fun
      (fun y hy => by simp [hT0' y hy, Real.zero_rpow (show w - 1 ≠ 0 by linarith)])
      open_box.measurableSet
  have hHne : ∀ y ∈ box, H y ≠ 0 := fun y hy => (show Order b H from ⟨v, hv, hvn, hHv⟩).ne hy
  -- `a ≥ 0` since `T` is bounded
  have ha : 0 ≤ a := by
    by_contra hd
    have hp := (show Order a T from ⟨u, hu, hun, hTu⟩).pole hd
    exact hp.unbdd ρ fun y hy => by
      rw [abs_of_nonneg (hT0 y hy)]; exact hTb y hy (hHne y hy)
  obtain ⟨κu, hκu, hlu⟩ := hu.lower hun
  obtain ⟨κv, hκv, hlv⟩ := hv.lower hvn
  have upos : ∀ y ∈ box, κu ≤ u y := by
    intro y hy
    have h1 := hT0 y hy
    rw [hTu y hy] at h1
    have hu0 : 0 ≤ u y := nonneg_of_mul_nonneg_right (by linarith) (laur_pos a hy)
    have := hlu y (box_tile hy)
    rwa [abs_of_nonneg hu0] at this
  -- exponents `b_i > -1` where `a_i = 0`
  have hb : ∀ i, a i = 0 → -1 < (b i : ℝ) := by
    intro i hai
    set r₀ := (∏ j, (1/2 : ℝ) ^ a j) * κu
    have hr₀ : 0 < r₀ := mul_pos (Finset.prod_pos fun j _ => zpow_pos (by norm_num) _) hκu
    have hint := (hmass r₀ hr₀).mono_set (subBox_sub i)
    have hint' : IntegrableOn (fun y => mono (fun i => (b i : ℝ)) y * v y) (subBox i) := by
      refine hint.congr_fun (fun y hy => ?_) (measurableSet_subBox i)
      have hyb := subBox_sub i hy
      have hle : r₀ ≤ T y := by
        rw [hTu y hyb]
        exact mul_le_mul (laur_lower ha hai hy) (upos y hyb) hκu.le (laur_pos a hyb).le
      simp only [hle, ite_true, hHv y hyb, laur_eq_mono]
    exact neg_one_lt_of_integrableOn_sub hκv (fun y hy => hlv y (box_tile hy)) i hint'
  refine ⟨2 + ∑ i, |(b i : ℝ)|, by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg ((b i : ℝ))); linarith,
    fun w hw => ?_⟩
  have hw1 : 0 ≤ w - 1 := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg ((b i : ℝ))); linarith
  have hc : ∀ i, -1 < cexp a b (w - 1) i := by
    intro i
    simp only [cexp]
    rcases eq_or_lt_of_le (ha i) with h | h
    · rw [← h]; simpa using hb i h.symm
    · have h1 : (1 : ℝ) ≤ a i := by exact_mod_cast h
      have hbi : -(b i : ℝ) ≤ ∑ i, |(b i : ℝ)| :=
        (neg_le_abs _).trans (Finset.single_le_sum (fun j _ => abs_nonneg ((b j : ℝ)))
          (Finset.mem_univ i))
      nlinarith
  have hK : ContinuousOn (Kf u v (w - 1)) tile := by
    unfold Kf
    exact (hu.cont.rpow_const fun _ _ => .inr hw1).mul hv.cont
  refine (integrableOn_mono_mul hc hK).congr_fun (fun y hy => ?_) open_box.measurableSet
  rw [hTu y hy, hHv y hy]
  exact (rpow_laur_identity hy (hκu.le.trans (upos y hy)) (w - 1)).symm

lemma integrableOn_box_of_charts {ι : Type} [Finite ι] {τ : ι → MapBox N} (hcov : Cover box τ)
    {f : BoxSpace N → ℝ} (h : ∀ k, IntegrableOn (fun y => |Rect.jac (τ k) y| * f (τ k y)) box) :
    IntegrableOn f box := by
  have h1 : IntegrableOn f (⋃ k, τ k '' box) :=
    integrableOn_finite_iUnion.mpr fun k => (chart_integrableOn_image (hcov.chart k) f).mpr (h k)
  have h2 : IntegrableOn f (box \ ⋃ k, τ k '' box) := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (null_compl_images hcov)]
    exact integrable_zero_measure
  exact (h2.union h1).mono_set fun y hy => by
    by_cases h : y ∈ ⋃ k, τ k '' box
    · exact .inr h
    · exact .inl ⟨hy, h⟩

end SemialgMoments.K.TameMassProof

open OAI.NumberTheory.Transcendence
open_orig Problem26.Thimble Problem26
namespace SemialgMoments.K

open_orig Problem26.TameMassProof

/-- **E1 (`TameMass`)** (cube paper, Lemma 6.3). -/
theorem tameMass : TameMass := by
  classical
  intro N F₀ g₀ ρ hF hg hFm hgm hρ hmass
  obtain ⟨J, hJ, hJe⟩ := jac_sig_sa (N := N)
  have hs := sa_sig (N := N)
  set t : BoxSpace N → ℝ := fun y => ‖F₀ (sig y)‖ with ht_def
  set h : BoxSpace N → ℝ := fun y => |J y| * ‖g₀ (sig y)‖ with hh_def
  have hts : SA kk t := by simp only [ht_def]; sadef
  have hhs : SA kk h := by simp only [hh_def]; sadef
  obtain ⟨ι, _, τ, hcov, hP⟩ := Rect.complete N ![t, h] (by
    intro i
    fin_cases i
    · simpa using hts
    · simpa using hhs)
  have := Fintype.ofFinite ι
  -- mass hypothesis on the cube
  have hmassBox : ∀ r : ℝ, 0 < r → IntegrableOn (fun y => if r ≤ t y then h y else 0) Rect.box := by
    intro r hr
    have hS : MeasurableSet {u | r ≤ ‖F₀ u‖} := measurableSet_le measurable_const hFm.norm
    have hi : Integrable (fun u => if r ≤ ‖F₀ u‖ then ‖g₀ u‖ else 0) := by
      have := (integrable_indicator_iff hS).mpr (hmass r hr).norm
      refine this.congr (Eventually.of_forall fun u => ?_)
      by_cases hu : r ≤ ‖F₀ u‖ <;> simp [Set.indicator, hu]
    refine ((integrable_sig_iff _).mp hi).congr_fun (fun y hy => ?_) open_box.measurableSet
    simp only [smul_eq_mul, ht_def, hh_def, hJe hy]
    split_ifs <;> simp
  -- per chart
  have hchart : ∀ k, ∃ W : ℝ, 2 ≤ W ∧ ∀ w, W ≤ w → IntegrableOn
      (fun y => t (τ k y) ^ (w - 1) * (|Rect.jac (τ k) y| * h (τ k y))) Rect.box := by
    intro k
    refine TameMassProof.chart_tame (ρ := ρ) ?_ ?_ (fun y _ => norm_nonneg _) ?_ ?_
    · simpa [Function.comp_def] using (hP k).2 0
    · exact (hP k).1.abs.mul (by simpa [Function.comp_def] using (hP k).2 1)
    · intro y _ hne
      have h1 : h (τ k y) ≠ 0 := right_ne_zero_of_mul hne
      have h2 : ‖g₀ (sig (τ k y))‖ ≠ 0 := right_ne_zero_of_mul h1
      exact hρ _ (norm_ne_zero_iff.mp h2)
    · intro r hr
      refine (cover_integrableOn_chart hcov (hmassBox r hr) k).congr_fun (fun y _ => ?_)
        open_box.measurableSet
      by_cases hr' : r ≤ t (τ k y) <;> simp only [hr', ite_true, ite_false, mul_zero]
  choose W hW2 hWi using hchart
  refine ⟨2 + ∑ k, W k, ?_, ?_⟩
  · have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => (by linarith [hW2 k] : 0 ≤ W k))
    linarith
  have hWle : ∀ k, W k ≤ 2 + ∑ k, W k := fun k => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (by linarith [hW2 j] : 0 ≤ W j))
      (Finset.mem_univ k)
    linarith
  set w₀ := 2 + ∑ k, W k
  rw [integrable_sig_iff]
  have hbox : IntegrableOn (fun y => t y ^ (w₀ - 1) * h y) Rect.box :=
    integrableOn_box_of_charts hcov fun k => (hWi k w₀ (hWle k)).congr_fun
      (fun y _ => by ring) open_box.measurableSet
  refine hbox.congr_fun (fun y hy => ?_) open_box.measurableSet
  simp only [smul_eq_mul, ht_def, hh_def, hJe hy]
  ring

end SemialgMoments.K

end
