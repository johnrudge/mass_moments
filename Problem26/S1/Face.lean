module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ready
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# S1, the face argument (abstract part)

This is the line argument of Section 8 of the paper (Lemma 8.6).

Setting: on the closed cube `tile ⊂ ℝ^N`, two continuous functions `h` (a component of the
bounded form `f/√(1+|f|²)` in a chart) and `E` (the bounded form `D/(1+D)` in the chart).
Hypothesis `LineBound h E`: on the open cube, along the coordinate direction `i`, `h` has a
derivative bounded by `C_ε · E/(1-E)` on `{u_i ≥ ε}` (this is what the log-derivative bound
gives in a chart).

* `line_const`: if `E` vanishes on a coordinate segment `{update v i r : r ∈ [v_i, s]}` of the
  closed cube, with `v_i > 0`, `s > 0`, then `h` takes the same value at both ends. Proof: push the
  segment into the open cube by the contraction `x ↦ (1-t)x + t/2`, apply the mean value
  inequality there (derivative `≤ 2Cη` since `E ≤ η` near the segment by uniform continuity),
  and let `t → 0`.
* `corner_eq`: if `E` vanishes on all points of the closed cube that vanish where `p` vanishes,
  then `h p = h (corner p)` (move the non-zero coordinates of `p` one at a time to `1`).
-/

@[expose] public section
noncomputable section

namespace Problem26.S1

open OAI.NumberTheory.Transcendence Rect Set Filter Topology Metric

variable {N : ℕ}

/-- Derivative bound along coordinate lines in the open cube. -/
def LineBound (h E : BoxSpace N → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ (box : Set (BoxSpace N)), ∀ i, ε ≤ w i →
    E w < 1 ∧ ∃ d, HasDerivAt (fun s => h (Function.update w i s)) d (w i) ∧
      |d| ≤ C * (E w / (1 - E w))

/-- The contraction towards the centre of the cube. -/
def shrink (t : ℝ) (x : BoxSpace N) : BoxSpace N := fun k => (1 - t) * x k + t * (1 / 2)

lemma shrink_mem_box {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {x : BoxSpace N} (hx : x ∈ tile) :
    shrink t x ∈ box := by
  rw [mem_box]
  intro k
  have := mem_tile.mp hx k
  simp only [shrink, mem_Ioo]
  constructor <;> nlinarith [ht.1, ht.2, this.1, this.2]

lemma shrink_dist {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {x : BoxSpace N} (hx : x ∈ tile) :
    dist (shrink t x) x ≤ t := by
  refine (dist_pi_le_iff ht.1.le).mpr fun k => ?_
  have := mem_tile.mp hx k
  simp only [shrink, Real.dist_eq]
  rw [abs_le]
  constructor <;> nlinarith [ht.1, ht.2, this.1, this.2]

lemma shrink_update (t : ℝ) (x : BoxSpace N) (i : Fin N) (r : ℝ) :
    shrink t (Function.update x i r) = Function.update (shrink t x) i ((1 - t) * r + t * (1/2)) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [shrink]
  · simp [shrink, Function.update_of_ne hk]

lemma update_mem_tile {x : BoxSpace N} (hx : x ∈ tile) {i : Fin N} {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) : Function.update x i r ∈ tile := by
  rw [mem_tile]
  intro k
  by_cases hk : k = i
  · subst hk; simpa using hr
  · simpa [Function.update_of_ne hk] using mem_tile.mp hx k

lemma shrink_ge {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    min a (1/2) ≤ (1 - t) * a + t * (1/2) := by
  rcases le_total a (1/2) with h | h
  · rw [min_eq_left h]; nlinarith [ht.1, ht.2]
  · rw [min_eq_right h]; nlinarith [ht.1, ht.2]

/-- **Line lemma.** -/
theorem line_const {h E : BoxSpace N → ℝ} (hh : ContinuousOn h tile) (hE : ContinuousOn E tile)
    (hb : LineBound h E) {v : BoxSpace N} (hv : v ∈ tile) (i : Fin N) (hvi : 0 < v i)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    (hz : ∀ r ∈ uIcc (v i) s, E (Function.update v i r) = 0) :
    h (Function.update v i s) = h v := by
  set v' := Function.update v i s with hv'
  have hv'm : v' ∈ tile := update_mem_tile hv ⟨hs.1.le, hs.2⟩
  have hvi1 : v i ∈ Icc (0:ℝ) 1 := mem_tile.mp hv i
  set ε := min (min (v i) s) (1/2) with hε
  have hε0 : 0 < ε := lt_min (lt_min hvi hs.1) (by norm_num)
  obtain ⟨C, hC0, hC⟩ := hb ε hε0
  have hUC := (compact_tile.uniformContinuousOn_of_continuous hE)
  rw [Metric.uniformContinuousOn_iff] at hUC
  -- it suffices to bound the difference by `2Cη + 2θ` for all small `η, θ`
  refine eq_of_abs_sub_le_all fun θ hθ => ?_
  -- choose η with `2Cη ≤ θ/3`
  set η := min (1/2) (θ / (3 * (2 * C + 1))) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hθ (by positivity))
  have hη2 : η ≤ 1/2 := min_le_left _ _
  have hCη : 2 * C * η ≤ θ / 3 := by
    have h1 : η ≤ θ / (3 * (2 * C + 1)) := min_le_right _ _
    have h2 : 2 * C * η ≤ (2 * C + 1) * η := by nlinarith
    calc 2 * C * η ≤ (2 * C + 1) * η := h2
      _ ≤ (2 * C + 1) * (θ / (3 * (2 * C + 1))) := by gcongr
      _ = θ / 3 := by field_simp
  obtain ⟨δ, hδ, hδE⟩ := hUC η hη0
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousWithinAt_iff.mp (hh v hv) (θ / 3) (by linarith)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousWithinAt_iff.mp (hh v' hv'm) (θ / 3) (by linarith)
  set t := min (min (δ / 2) (δ1 / 2)) (min (δ2 / 2) (1 / 2)) with ht
  have ht0 : 0 < t := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith)
    (by norm_num))
  have htδ : t < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have htδ1 : t < δ1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
    (by linarith)
  have htδ2 : t < δ2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith)
  have ht1 : t ∈ Ioo (0:ℝ) 1 := ⟨ht0, lt_of_le_of_lt ((min_le_right _ _).trans
    (min_le_right _ _)) (by norm_num)⟩
  set a := shrink t v
  set b := shrink t v'
  have ha : a ∈ tile := box_tile (shrink_mem_box ht1 hv)
  have hb' : b ∈ tile := box_tile (shrink_mem_box ht1 hv'm)
  have hba : b = Function.update a i ((1 - t) * s + t * (1/2)) := shrink_update t v i s
  -- the mean value step
  set g : ℝ → ℝ := fun ρ => h (Function.update a i ρ)
  set ρ0 := (1 - t) * v i + t * (1/2)
  set ρ1 := (1 - t) * s + t * (1/2)
  have hρ0 : a i = ρ0 := by simp [a, shrink, ρ0]
  have key : ∀ ρ ∈ uIcc ρ0 ρ1, ∃ d, HasDerivAt g d ρ ∧ |d| ≤ 2 * C * η := by
    intro ρ hρ
    -- `ρ` comes from `r ∈ [v i, s]`
    set r := (ρ - t * (1/2)) / (1 - t)
    have h1t : 0 < 1 - t := by linarith [ht1.2]
    have hρr : ρ = (1 - t) * r + t * (1/2) := by simp only [r]; field_simp; ring
    have hr : r ∈ uIcc (v i) s := by
      rcases le_total (v i) s with hle | hle
      · rw [uIcc_of_le hle]
        rw [uIcc_of_le (by simp only [ρ0, ρ1]; nlinarith)] at hρ
        simp only [ρ0, ρ1] at hρ
        constructor
        · rw [le_div_iff₀ h1t]; nlinarith [hρ.1]
        · rw [div_le_iff₀ h1t]; nlinarith [hρ.2]
      · rw [uIcc_of_ge hle]
        rw [uIcc_of_ge (by simp only [ρ0, ρ1]; nlinarith)] at hρ
        simp only [ρ0, ρ1] at hρ
        constructor
        · rw [le_div_iff₀ h1t]; nlinarith [hρ.1]
        · rw [div_le_iff₀ h1t]; nlinarith [hρ.2]
    have hr01 : r ∈ Icc (0:ℝ) 1 := by
      have hs01 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
      rcases le_total (v i) s with hle | hle
      · rw [uIcc_of_le hle] at hr
        exact ⟨hvi1.1.trans hr.1, hr.2.trans hs.2⟩
      · rw [uIcc_of_ge hle] at hr
        exact ⟨hs.1.le.trans hr.1, hr.2.trans hvi1.2⟩
    set x := Function.update v i r
    have hx : x ∈ tile := update_mem_tile hv hr01
    have hq : Function.update a i ρ = shrink t x := by
      rw [shrink_update, hρr]
    have hqbox : Function.update a i ρ ∈ box := hq ▸ shrink_mem_box ht1 hx
    have hqi : (Function.update a i ρ) i = ρ := by simp
    have hεq : ε ≤ ρ := by
      rw [hρr]
      refine le_trans ?_ (shrink_ge ht1 hr01)
      refine min_le_min ?_ le_rfl
      rcases le_total (v i) s with hle | hle
      · rw [uIcc_of_le hle] at hr
        exact (min_le_left _ _).trans hr.1
      · rw [uIcc_of_ge hle] at hr
        exact (min_le_right _ _).trans hr.1
    obtain ⟨hE1, d, hd, hdb⟩ := hC _ hqbox i (by rw [hqi]; exact hεq)
    have hEq : E (Function.update a i ρ) < η := by
      have := hδE _ (box_tile hqbox) _ hx (by rw [hq]; exact (shrink_dist ht1 hx).trans_lt htδ)
      rw [hz r hr, Real.dist_eq, sub_zero] at this
      exact lt_of_abs_lt this
    refine ⟨d, ?_, ?_⟩
    · have := hd
      simp only [Function.update_idem, hqi] at this
      exact this
    · refine hdb.trans ?_
      have : E (Function.update a i ρ) / (1 - E (Function.update a i ρ)) ≤ 2 * η := by
        rcases le_total (E (Function.update a i ρ)) 0 with hneg | hpos
        · exact (div_nonpos_of_nonpos_of_nonneg hneg (by linarith)).trans (by linarith)
        · rw [div_le_iff₀ (by linarith)]
          nlinarith
      calc C * (E (Function.update a i ρ) / (1 - E (Function.update a i ρ)))
          ≤ C * (2 * η) := mul_le_mul_of_nonneg_left this hC0
        _ = 2 * C * η := by ring
  choose! dg hdg hdgb using key
  have hmv : ‖g ρ1 - g ρ0‖ ≤ 2 * C * η * ‖ρ1 - ρ0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ρ hρ => (hdg ρ hρ).hasDerivWithinAt) (fun ρ hρ => by
        rw [Real.norm_eq_abs]; exact hdgb ρ hρ)
      (convex_uIcc ρ0 ρ1) left_mem_uIcc right_mem_uIcc
  have hga : g ρ0 = h a := by simp only [g, ← hρ0, Function.update_eq_self]
  have hgb : g ρ1 = h b := by simp only [g, hba]
  rw [hga, hgb, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hρd : |ρ1 - ρ0| ≤ 1 := by
    simp only [ρ0, ρ1]
    rw [abs_le]
    constructor <;> nlinarith [ht1.1, ht1.2, hvi1.1, hvi1.2, hs.1, hs.2]
  have hab : |h b - h a| ≤ θ / 3 := by
    calc |h b - h a| ≤ 2 * C * η * |ρ1 - ρ0| := hmv
      _ ≤ 2 * C * η * 1 := mul_le_mul_of_nonneg_left hρd (by positivity)
      _ ≤ θ / 3 := by linarith
  have hav : |h a - h v| < θ / 3 := by
    have := h1 ha ((shrink_dist ht1 hv).trans_lt htδ1)
    rwa [Real.dist_eq] at this
  have hbv : |h b - h v'| < θ / 3 := by
    have := h2 hb' ((shrink_dist ht1 hv'm).trans_lt htδ2)
    rwa [Real.dist_eq] at this
  calc |h v' - h v| = |(h b - h a) + (h a - h v) - (h b - h v')| := by ring_nf
    _ ≤ |h b - h a| + |h a - h v| + |h b - h v'| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ θ := by linarith

/-- The corner of the closed cube attached to the zero pattern of `p`. -/
def corner (p : BoxSpace N) : BoxSpace N := fun k => if p k = 0 then 0 else 1

/-- Partial moves towards the corner. -/
def partialCorner (p : BoxSpace N) (S : Finset (Fin N)) : BoxSpace N :=
  fun k => if k ∈ S ∧ p k ≠ 0 then 1 else p k

lemma partialCorner_mem {p : BoxSpace N} (hp : p ∈ tile) (S : Finset (Fin N)) :
    partialCorner p S ∈ tile := by
  rw [mem_tile]
  intro k
  simp only [partialCorner]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact mem_tile.mp hp k

/-- **Corner lemma.** -/
theorem corner_eq {h E : BoxSpace N → ℝ} (hh : ContinuousOn h tile) (hE : ContinuousOn E tile)
    (hb : LineBound h E) {p : BoxSpace N} (hp : p ∈ tile)
    (hz : ∀ x ∈ tile, (∀ k, p k = 0 → x k = 0) → E x = 0) :
    h p = h (corner p) := by
  classical
  have step : ∀ S : Finset (Fin N), h (partialCorner p S) = h p := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1
    | @insert a S haS ih =>
      by_cases hpa : p a = 0
      · rw [← ih]; congr 1; funext k
        simp only [partialCorner, Finset.mem_insert]
        by_cases hk : k = a
        · subst hk; simp [hpa]
        · simp [hk]
      · have hpa' : 0 < p a := lt_of_le_of_ne (mem_tile.mp hp a).1 (Ne.symm hpa)
        have heq : partialCorner p (insert a S) = Function.update (partialCorner p S) a 1 := by
          funext k
          by_cases hk : k = a
          · subst hk; simp [partialCorner, hpa]
          · simp [partialCorner, hk]
        have hva : partialCorner p S a = p a := by simp [partialCorner, haS]
        rw [heq, ← ih]
        refine line_const hh hE hb (partialCorner_mem hp S) a (hva ▸ hpa') ⟨one_pos, le_rfl⟩ ?_
        intro r hr
        rw [hva, uIcc_of_le (mem_tile.mp hp a).2] at hr
        refine hz _ (update_mem_tile (partialCorner_mem hp S) ⟨hpa'.le.trans hr.1, hr.2⟩) ?_
        intro k hk
        have hka : k ≠ a := fun e => hpa (e ▸ hk)
        simp [Function.update_of_ne hka, partialCorner, hk]
  have := step Finset.univ
  rw [← this]
  congr 1
  funext k
  by_cases hk : p k = 0 <;> simp [partialCorner, corner, hk]

end Problem26.S1
