module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.RootAux
public import SemialgMoments.K.Base
public import SemialgMoments.K.RectFirm

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `OAI.NumberTheory.Transcendence.MumfordTate.KZ.RootAux`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig OAI.NumberTheory.Transcendence.Rect
namespace SemialgMoments.K.Rect

open Set Filter Topology

open Polynomial

/-! ## Dominant balance at a nonzero root -/

private lemma two_terms {ι : Type*} [Fintype ι] [LinearOrder ι] (f : ι → ℝ)
    (h : ∑ i, f i = 0) (hne : ∃ i, f i ≠ 0) :
    let d : ℝ := Fintype.card ι
    ∃ i j, i < j ∧ 0 < |f i| ∧ 0 < |f j| ∧ |f i| ≤ d * |f j| ∧ |f j| ≤ d * |f i| := by
  intro d
  obtain ⟨k, hk⟩ := hne
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => |f i|) Finset.univ_nonempty
  have hi0 := (abs_pos.mpr hk).trans_le (hi k (Finset.mem_univ _))
  let s := Finset.univ.erase i
  have hs : |f i| ≤ ∑ j ∈ s, |f j| := by
    apply le_trans _ (Finset.abs_sum_le_sum_abs _ _)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    rw [eq_neg_of_add_eq_zero_left h, abs_neg]
  have hsne : s.Nonempty := by
    by_contra! hn
    rw [hn, Finset.sum_empty] at hs
    exact hi0.not_ge hs
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun j => |f j|) hsne
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast Fintype.card_pos (α:=ι)
  have hij : |f i| ≤ d * |f j| := by
    apply hs.trans
    calc
      _ ≤ ∑ _k ∈ s, |f j| := Finset.sum_le_sum hmax
      _ = (s.card:ℝ)*|f j| := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [d]; exact_mod_cast s.card_le_univ) (abs_nonneg _)
  have hj0 : 0 < |f j| := pos_of_mul_pos_right (hi0.trans_le hij) (zero_le_one.trans hd)
  have hji : |f j| ≤ d * |f i| :=
    (hi j (Finset.mem_univ _)).trans (le_mul_of_one_le_left hi0.le hd)
  rcases (Finset.mem_erase.mp hj).1.lt_or_gt with hlt|hlt
  · exact ⟨j, i, hlt, hj0, hi0, hji, hij⟩
  · exact ⟨i, j, hlt, hi0, hj0, hij, hji⟩

/-! ## Choosing the center for padding -/

end SemialgMoments.K.Rect
