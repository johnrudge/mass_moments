module

public import Problem26.Thimble.Claims
public import Problem26.ThmZ.World
public import Problem26.ThmZ.Charts
public import Problem26.ThmZ.OneChart
public import Problem26.ThmZ.IBP

/-!
# E1: the tame mass lemma `TameMass` (paper, Lemma 6.3)

Transport `ℝ^N` to the open cube by `ThmZ.sig`; there `t = |F₀ ∘ σ|`, `h = |jac σ| |g₀ ∘ σ|`.
Rectilinearise `(t, h)` by `Rect.complete`. On a chart `τ`: `T = t ∘ τ`, `H = |jac τ| · h ∘ τ`
are `Ready`. If `H ≢ 0` and `T ≢ 0`: `T = y^a u`, `H = y^b v` (units `u, v`), `a ≥ 0` (since
`T ≤ ρ` where `H ≠ 0`), and for `a_i = 0` the sub-box `{y_i ∈ (0,1), y_j ∈ (1/2,1) (j ≠ i)}` lies
in `{T ≥ r₀}`, so finite mass there forces `b_i > -1`. Hence `T^{w-1} H = y^{(w-1)a+b} u^{w-1} v`
is integrable for `w ≥ 2 + Σ|b_i|`. Sum over charts (complement of the chart images is null).
-/

open MeasureTheory Set Filter Topology
open OAI.NumberTheory.Transcendence Geo Rect Problem26.ThmZ

@[expose] public section
noncomputable section

namespace Problem26.TameMassProof

variable {N : ℕ}

/-- The sub-box `{y_i ∈ (0,1), y_j ∈ (1/2,1) for j ≠ i}`. -/
def subBox (i : Fin N) : Set (BoxSpace N) :=
  univ.pi fun j => if j = i then Ioo 0 1 else Ioo (1/2) 1

lemma subBox_sub (i : Fin N) : subBox i ⊆ box := by
  intro y hy
  rw [mem_box]
  intro j
  have := hy j (mem_univ _)
  by_cases hj : j = i
  · simpa [hj] using this
  · simp only [hj, ite_false, mem_Ioo] at this
    exact ⟨by linarith [this.1], this.2⟩

lemma measurableSet_subBox (i : Fin N) : MeasurableSet (subBox i) :=
  MeasurableSet.univ_pi fun j => by by_cases hj : j = i <;> simp [hj, measurableSet_Ioo]

/-- Variant of `ThmZ.neg_one_lt_of_integrableOn` with integrability on the sub-box only. -/
lemma neg_one_lt_of_integrableOn_sub {c : Fin N → ℝ} {K : BoxSpace N → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hK : ∀ y ∈ box, κ ≤ |K y|) (i : Fin N)
    (hi : IntegrableOn (fun y => mono c y * K y) (subBox i)) : -1 < c i := by
  classical
  let I : Fin N → Set ℝ := fun j => if j = i then Ioo 0 1 else Ioo (1/2) 1
  let A : Set (BoxSpace N) := univ.pi I
  have hA : A ⊆ box := subBox_sub i
  have hAm : MeasurableSet A := measurableSet_subBox i
  have hm : IntegrableOn (mono c) A := by
    refine Integrable.mono' (hi.norm.div_const κ) (measurable_mono c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hAm] with y hy
    have hy := hA hy
    rw [Real.norm_eq_abs, abs_of_pos (mono_pos c hy), le_div_iff₀ hκ, norm_mul,
      Real.norm_eq_abs, abs_of_pos (mono_pos c hy)]
    exact mul_le_mul_of_nonneg_left (hK y hy) (mono_pos c hy).le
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
    refine Integrable.mono' (hm.div_const m)
      ((measurable_pi_apply i).pow_const (c i)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hAm] with y hy
    have hyb := hA hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (box_pos hyb i) _), le_div_iff₀ hm0,
      mul_comm]
    exact hlow y hy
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

lemma laur_eq_mono (d : Fin N → ℤ) (y : BoxSpace N) : laur d y = mono (fun i => (d i : ℝ)) y :=
  laur_eq_prod_rpow d y

/-- Lower bound for `laur a` on the sub-box when `a ≥ 0` and `a_i = 0`. -/
lemma laur_lower {a : Fin N → ℤ} (ha : 0 ≤ a) {i : Fin N} (hai : a i = 0) {y : BoxSpace N}
    (hy : y ∈ subBox i) : ∏ j, (1/2 : ℝ) ^ a j ≤ laur a y := by
  unfold laur
  refine Finset.prod_le_prod₀ (fun j _ => zpow_nonneg (by norm_num) _) fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [hai]
  · have hyj := hy j (mem_univ _)
    simp only [hj, ite_false, mem_Ioo] at hyj
    have h0 : 0 ≤ a j := ha j
    rw [← Int.toNat_of_nonneg h0]
    simp only [zpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hyj.1.le _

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

end Problem26.TameMassProof

namespace Problem26.Thimble

open Problem26.TameMassProof

/-- **E1 (`TameMass`)** (paper, Lemma 6.3). -/
theorem tameMass : TameMass := by
  classical
  intro N F₀ g₀ ρ hF hg hFm hgm hρ hmass
  obtain ⟨J, hJ, hJe⟩ := jac_sig_sa (N := N)
  have hs := sa_sig (N := N)
  set t : BoxSpace N → ℝ := fun y => ‖F₀ (sig y)‖ with ht_def
  set h : BoxSpace N → ℝ := fun y => |J y| * ‖g₀ (sig y)‖ with hh_def
  have hts : SA ∅ t := by simp only [ht_def]; sadef
  have hhs : SA ∅ h := by simp only [hh_def]; sadef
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
    refine chart_tame (ρ := ρ) ?_ ?_ (fun y _ => norm_nonneg _) ?_ ?_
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

end Problem26.Thimble

end
