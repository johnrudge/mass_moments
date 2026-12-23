module

public import Problem26.ThmZ.Mono
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZStatement

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.Mono`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo
open_orig OAI.NumberTheory.Transcendence.Rect

variable {N : ℕ}

open Classical in
/-- The continuous extension to the closed cube of an SA function on the open cube is SA. -/
lemma sa_tile_ext {f F : BoxSpace N → ℝ} (hf : ContinuousOn f tile) (hF : SA kk F)
    (hEq : EqOn f F box) : SA kk (fun p => if p ∈ tile then f p else 0) := by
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

end SemialgMoments.K.ThmZ
