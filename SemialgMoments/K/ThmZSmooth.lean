module

public import Problem26.ThmZ.Smooth
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZJacSA
public import SemialgMoments.K.ThmZMono

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.Smooth`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo
open_orig OAI.NumberTheory.Transcendence.Rect
open scoped ContDiff

variable {N : ℕ}

/-- Smooth on the closed cube and SA on the open cube. -/
def SmoothSA (v : BoxSpace N → ℝ) : Prop :=
  ContDiffOn ℝ ∞ v tile ∧ ∃ V, SA kk V ∧ EqOn v V box

namespace SmoothSA

variable {u v : BoxSpace N → ℝ}

lemma contDiffOn (hv : SmoothSA v) {n : WithTop ℕ∞} (hn : n ≤ ∞) : ContDiffOn ℝ n v tile :=
  hv.1.of_le hn

lemma continuousOn (hv : SmoothSA v) : ContinuousOn v tile := hv.1.continuousOn

lemma dpart (hv : SmoothSA v) (j : Fin N) : SmoothSA (Problem26.ThmZ.dpart v j) := by
  obtain ⟨hs, V, hV, hEq⟩ := hv
  refine ⟨?_, pd V j, sa_pd hV j, fun x hx => dpart_eq_pd (hs.of_le (by simp)) hEq hx j⟩
  have h := hs.fderivWithin uniqueDiffOn_tile (m := ∞) (by simp)
  exact h.clm_apply contDiffOn_const

lemma continuousOn_dpart (hv : SmoothSA v) (j : Fin N) :
    ContinuousOn (Problem26.ThmZ.dpart v j) tile := (hv.dpart j).continuousOn

lemma mul (hu : SmoothSA u) (hv : SmoothSA v) : SmoothSA (fun x => u x * v x) := by
  obtain ⟨hs, U, hU, hEU⟩ := hu
  obtain ⟨ht, V, hV, hEV⟩ := hv
  exact ⟨hs.mul ht, fun x => U x * V x, by sadef, fun x hx => by simp [hEU hx, hEV hx]⟩

lemma add (hu : SmoothSA u) (hv : SmoothSA v) : SmoothSA (fun x => u x + v x) := by
  obtain ⟨hs, U, hU, hEU⟩ := hu
  obtain ⟨ht, V, hV, hEV⟩ := hv
  exact ⟨hs.add ht, fun x => U x + V x, by sadef, fun x hx => by simp [hEU hx, hEV hx]⟩

lemma sub (hu : SmoothSA u) (hv : SmoothSA v) : SmoothSA (fun x => u x - v x) := by
  obtain ⟨hs, U, hU, hEU⟩ := hu
  obtain ⟨ht, V, hV, hEV⟩ := hv
  exact ⟨hs.sub ht, fun x => U x - V x, by sadef, fun x hx => by simp [hEU hx, hEV hx]⟩

lemma const (c : ℚ) : SmoothSA (fun _ : BoxSpace N => (c : ℝ)) :=
  ⟨contDiffOn_const, fun _ => (c : ℝ), by sadef, fun _ _ => rfl⟩

lemma one_sub_coord (j : Fin N) : SmoothSA (fun x : BoxSpace N => 1 - x j) :=
  ⟨contDiffOn_const.sub (contDiff_apply ℝ ℝ j).contDiffOn, fun x => 1 - x j, by sadef,
    fun _ _ => rfl⟩

lemma inv (hu : SmoothSA u) (hpos : ∀ x ∈ tile, 0 < u x) : SmoothSA (fun x => (u x)⁻¹) := by
  obtain ⟨hs, U, hU, hEU⟩ := hu
  exact ⟨hs.inv fun x hx => (hpos x hx).ne', fun x => (U x)⁻¹, by sadef,
    fun x hx => by simp [hEU hx]⟩

lemma of_gate (hg : Gate v) (hV : ∃ V, SA kk V ∧ EqOn v V box) : SmoothSA v :=
  ⟨hg.smooth.of_le le_top, hV⟩

end SmoothSA

end SemialgMoments.K.ThmZ
