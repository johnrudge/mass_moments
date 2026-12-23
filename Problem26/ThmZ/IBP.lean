module

public import Problem26.ThmZ.Smooth

/-!
# Boundary-free integration by parts on the cube (paper, Section 7.2)

For `e > -1` and `φ ∈ C¹[0,1]`, differentiating `s^{e+1}(1-s)φ(s)` gives
`(e+1) ∫₀¹ s^e φ = ∫₀¹ s^{e+1} ((e+2) φ - (1-s) φ')` with no boundary terms (paper, Lemma 7.2). On
the cube (Fubini in the coordinate `j`):
`(c_j+1) ∫ y^c U = ∫ y^{c+e_j} ((c_j+2) U - (1-y_j) ∂_j U)`.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo
open scoped ContDiff

variable {N : ℕ}

lemma integrableOn_Ioo_of_Icc {f : ℝ → ℝ} (h : IntegrableOn f (Icc 0 1)) :
    IntegrableOn f (Ioo 0 1) := h.mono_set Ioo_subset_Icc_self

/-- `s^e φ` is integrable on `(0,1)` for `e > -1` and `φ` continuous on `[0,1]`. -/
lemma integrableOn_rpow_mul {e : ℝ} (he : -1 < e) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    IntegrableOn (fun s => s ^ e * φ s) (Ioo 0 1) := by
  have h1 : IntegrableOn (fun s : ℝ => s ^ e) (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact integrableOn_Ioo_rpow he
  exact integrableOn_Ioo_of_Icc (h1.mul_continuousOn hφ isCompact_Icc)

lemma continuousOn_rpow_pos {p : ℝ} (hp : 0 < p) : ContinuousOn (fun s : ℝ => s ^ p) (Icc 0 1) :=
  (Real.continuous_rpow_const hp.le).continuousOn

/-- **One-variable boundary-free integration by parts.** -/
theorem ibp_1d {e : ℝ} (he : -1 < e) {φ φ' : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hφ' : ContinuousOn φ' (Icc 0 1)) (hd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt φ (φ' s) s) :
    (e + 1) * ∫ s in Ioo (0:ℝ) 1, s ^ e * φ s =
      ∫ s in Ioo (0:ℝ) 1, s ^ (e + 1) * ((e + 2) * φ s - (1 - s) * φ' s) := by
  have he1 : 0 < e + 1 := by linarith
  set G : ℝ → ℝ := fun s => s ^ (e + 1) * ((1 - s) * φ s)
  set G' : ℝ → ℝ := fun s => (e + 1) * (s ^ e * φ s) - (e + 2) * (s ^ (e + 1) * φ s) +
    s ^ (e + 1) * ((1 - s) * φ' s)
  have i1 : IntegrableOn (fun s => s ^ e * φ s) (Ioo 0 1) := integrableOn_rpow_mul he hφ
  have i2 : IntegrableOn (fun s => s ^ (e + 1) * φ s) (Ioo 0 1) :=
    integrableOn_Ioo_of_Icc (((continuousOn_rpow_pos he1).mul hφ).integrableOn_compact isCompact_Icc)
  have i3 : IntegrableOn (fun s => s ^ (e + 1) * ((1 - s) * φ' s)) (Ioo 0 1) :=
    integrableOn_Ioo_of_Icc (((continuousOn_rpow_pos he1).mul
      ((continuousOn_const.sub continuousOn_id).mul hφ')).integrableOn_compact isCompact_Icc)
  have hG' : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt G (G' s) s := by
    intro s hs
    have h1 := Real.hasDerivAt_rpow_const (x := s) (p := e + 1) (.inl hs.1.ne')
    have h2 := ((hasDerivAt_id s).const_sub 1).mul (hd s hs)
    have := h1.mul h2
    convert this using 1
    · funext x; simp [G]
    · simp only [G', id, Pi.mul_apply]
      rw [show e + 1 - 1 = e by ring, Real.rpow_add_one hs.1.ne']
      ring
  have hGc : ContinuousOn G (Icc 0 1) :=
    (continuousOn_rpow_pos he1).mul ((continuousOn_const.sub continuousOn_id).mul hφ)
  have hint : IntervalIntegrable G' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact ((i1.const_mul _).sub (i2.const_mul _)).add i3
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGc hG' hint
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hFTC
  have hG1 : G 1 = 0 := by simp [G]
  have hG0 : G 0 = 0 := by simp [G, Real.zero_rpow he1.ne']
  rw [hG1, hG0, sub_zero] at hFTC
  have hsplit : ∫ s in Ioo (0:ℝ) 1, G' s = (e + 1) * (∫ s in Ioo (0:ℝ) 1, s ^ e * φ s) -
      (e + 2) * (∫ s in Ioo (0:ℝ) 1, s ^ (e + 1) * φ s) +
      ∫ s in Ioo (0:ℝ) 1, s ^ (e + 1) * ((1 - s) * φ' s) := by
    have h := integral_add ((i1.const_mul (e+1)).sub (i2.const_mul (e+2))) i3
    have h' := integral_sub (i1.const_mul (e+1)) (i2.const_mul (e+2))
    simp only [Pi.sub_apply] at h h'
    simp only [G']
    rw [h, h', integral_const_mul, integral_const_mul]
  have hrhs : ∫ s in Ioo (0:ℝ) 1, s ^ (e + 1) * ((e + 2) * φ s - (1 - s) * φ' s) =
      (e + 2) * (∫ s in Ioo (0:ℝ) 1, s ^ (e + 1) * φ s) -
      ∫ s in Ioo (0:ℝ) 1, s ^ (e + 1) * ((1 - s) * φ' s) := by
    rw [← integral_const_mul, ← integral_sub (i2.const_mul _) i3]
    congr 1; funext s; ring
  rw [hrhs]
  linarith [hsplit, hFTC]

/-- Integrability of `mono c · K` on the cube for `K` continuous on the closed cube. -/
lemma integrableOn_mono_mul {c : Fin N → ℝ} (hc : ∀ i, -1 < c i) {K : BoxSpace N → ℝ}
    (hK : ContinuousOn K tile) : IntegrableOn (fun y => mono c y * K y) box := by
  obtain ⟨M, hM⟩ := compact_tile.exists_bound_of_continuousOn hK
  refine Integrable.mono' ((integrableOn_mono hc).const_mul M) ?_ ?_
  · exact (measurable_mono c).aestronglyMeasurable.mul
      ((hK.mono box_tile).aestronglyMeasurable open_box.measurableSet)
  · filter_upwards [ae_restrict_mem open_box.measurableSet] with y hy
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (mono_pos c hy), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM y (box_tile hy)) (mono_pos c hy).le

lemma mono_insertNth {n : ℕ} (c : Fin (n+1) → ℝ) (j : Fin (n+1)) (s : ℝ) (x : BoxSpace n) :
    mono c (Fin.insertNth j s x) = s ^ c j * ∏ k, x k ^ c (j.succAbove k) := by
  unfold mono
  rw [Fin.prod_univ_succAbove _ j]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma add_single_succAbove {n : ℕ} (c : Fin (n+1) → ℝ) (j : Fin (n+1)) (k : Fin n) :
    (c + Pi.single j 1 : Fin (n+1) → ℝ) (j.succAbove k) = c (j.succAbove k) := by
  simp [Fin.succAbove_ne]

lemma single_succAbove {n : ℕ} (j : Fin (n+1)) (k : Fin n) :
    (Pi.single j (1:ℝ) : Fin (n+1) → ℝ) (j.succAbove k) = 0 :=
  Pi.single_eq_of_ne (Fin.succAbove_ne j k) _

lemma insertNth_mem_tile {n : ℕ} (j : Fin (n+1)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {x : BoxSpace n}
    (hx : x ∈ box) : (Fin.insertNth j s x : BoxSpace (n+1)) ∈ tile := by
  rw [mem_tile]
  intro i
  induction i using Fin.succAboveCases j with
  | x => simpa using hs
  | p k => simpa using Ioo_subset_Icc_self (mem_box.mp hx k)

lemma insertNth_mem_box {n : ℕ} (j : Fin (n+1)) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {x : BoxSpace n}
    (hx : x ∈ box) : (Fin.insertNth j s x : BoxSpace (n+1)) ∈ box := by
  rw [mem_box]
  intro i
  induction i using Fin.succAboveCases j with
  | x => simpa using hs
  | p k => simpa using mem_box.mp hx k

lemma continuous_insertNth {n : ℕ} (j : Fin (n+1)) (x : BoxSpace n) :
    Continuous (fun s : ℝ => (Fin.insertNth j s x : BoxSpace (n+1))) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.succAboveCases j with
  | x => simp only [Fin.insertNth_apply_same]; exact continuous_id
  | p k => simpa using continuous_const

/-- **Boundary-free integration by parts on the cube** in the coordinate `j`. -/
theorem ibp_box {c : Fin N → ℝ} (hc : ∀ i, -1 < c i) {U : BoxSpace N → ℝ}
    (hU : ContDiffOn ℝ 1 U tile) (j : Fin N) :
    (c j + 1) * ∫ y in box, mono c y * U y =
      ∫ y in box, mono (c + Pi.single j 1) y * ((c j + 2) * U y - (1 - y j) * dpart U j y) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j.pos; omega⟩
  set μ : Fin (n+1) → Measure ℝ := fun _ => volume.restrict (Ioo (0:ℝ) 1) with hμ
  have hUc : ContinuousOn U tile := hU.continuousOn
  have hDc : ContinuousOn (dpart U j) tile :=
    (hU.continuousOn_fderivWithin uniqueDiffOn_tile le_rfl).clm_apply continuousOn_const
  have hc' : ∀ i, -1 < (c + Pi.single j 1 : Fin (n+1) → ℝ) i := by
    intro i
    have := hc i
    by_cases h : i = j
    · subst h; simp; linarith
    · simp [Pi.single_apply, h, this]
  have i1 : IntegrableOn (fun y => mono c y * U y) box := integrableOn_mono_mul hc hUc
  have i2 : IntegrableOn (fun y => mono (c + Pi.single j 1) y *
      ((c j + 2) * U y - (1 - y j) * dpart U j y)) box :=
    integrableOn_mono_mul hc' ((continuousOn_const.mul hUc).sub
      ((continuousOn_const.sub (continuous_apply j).continuousOn).mul hDc))
  have hmp := measurePreserving_piFinSuccAbove μ j
  have key : ∀ f : BoxSpace (n+1) → ℝ, IntegrableOn f box →
      ∫ y in box, f y = ∫ x, ∫ s, f (Fin.insertNth j s x) ∂(μ j)
        ∂(Measure.pi fun k => μ (j.succAbove k)) := by
    intro f hf
    rw [IntegrableOn, volume_restrict_box] at hf
    rw [volume_restrict_box]
    have hg : Integrable (fun p => f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm p))
        ((μ j).prod (Measure.pi fun k => μ (j.succAbove k))) := by
      have hcomp : (fun p => f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm p)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j) = f := by
        funext y; simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
      rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), hcomp]
      exact hf
    have h1 := hmp.integral_comp' (fun p => f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1, integral_prod_symm _ hg]
    rfl
  rw [key _ i1, key _ i2, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hbox : ∀ᵐ x ∂(Measure.pi fun k => μ (j.succAbove k)), x ∈ (box : Set (BoxSpace n)) := by
    have : (Measure.pi fun k => μ (j.succAbove k)) = (volume : Measure (BoxSpace n)).restrict box :=
      volume_restrict_box.symm
    rw [this]
    exact ae_restrict_mem open_box.measurableSet
  filter_upwards [hbox] with x hx
  simp only [mono_insertNth, Fin.insertNth_apply_same, Pi.add_apply,
    Pi.single_eq_same, single_succAbove, add_zero]
  set P := ∏ k, x k ^ c (j.succAbove k)
  have hcont := continuous_insertNth j x
  have hd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => U (Fin.insertNth j s x))
      (dpart U j (Fin.insertNth j s x)) s := by
    intro s hs
    have := hasDerivAt_line hU (insertNth_mem_box j hs hx) j
    simpa only [Fin.insertNth_apply_same, Fin.update_insertNth] using this
  have h1d := ibp_1d (hc j)
    (hUc.comp hcont.continuousOn fun s hs => insertNth_mem_tile j hs hx)
    (hDc.comp hcont.continuousOn fun s hs => insertNth_mem_tile j hs hx) hd
  have eq1 : ∫ s, s ^ c j * P * U (Fin.insertNth j s x) ∂(μ j) =
      P * ∫ s in Ioo (0:ℝ) 1, s ^ c j * U (Fin.insertNth j s x) := by
    rw [← integral_const_mul]; congr 1; funext s; ring
  have eq2 : ∫ s, s ^ (c j + 1) * P * ((c j + 2) * U (Fin.insertNth j s x) -
      (1 - s) * dpart U j (Fin.insertNth j s x)) ∂(μ j) =
      P * ∫ s in Ioo (0:ℝ) 1, s ^ (c j + 1) * ((c j + 2) * U (Fin.insertNth j s x) -
      (1 - s) * dpart U j (Fin.insertNth j s x)) := by
    rw [← integral_const_mul]; congr 1; funext s; ring
  simp only [Function.comp_apply] at h1d
  rw [eq1, eq2, ← h1d]
  ring

end Problem26.ThmZ
