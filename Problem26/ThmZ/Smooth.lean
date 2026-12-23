module

public import Problem26.ThmZ.JacSA
public import Problem26.ThmZ.Core
public import Mathlib.Analysis.Calculus.TangentCone.Pi

/-!
# The class of smooth SA functions on the closed cube

`SmoothSA v`: `v` is `C^∞` on the closed cube `tile` (within-derivatives) and agrees on the open
cube with an SA∅ function. Closed under the partial derivatives `dpart v j` (taken within `tile`),
products, sums, constants, coordinates, and inverses of functions positive on `tile`. Gate functions
with an SA representative on `box` are in the class (`Gate.smooth`). The class corresponds to the
ring `S_N` of Section 7.1 of the paper, which consists of real-analytic functions.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo
open scoped ContDiff

variable {N : ℕ}

/-- Smooth on the closed cube and SA on the open cube. -/
def SmoothSA (v : BoxSpace N → ℝ) : Prop :=
  ContDiffOn ℝ ∞ v tile ∧ ∃ V, SA ∅ V ∧ EqOn v V box

/-- Partial derivative within the closed cube. -/
def dpart (v : BoxSpace N → ℝ) (j : Fin N) (x : BoxSpace N) : ℝ :=
  fderivWithin ℝ v tile x (Pi.single j 1)

lemma uniqueDiffOn_tile : UniqueDiffOn ℝ (tile : Set (BoxSpace N)) := by
  unfold tile
  exact UniqueDiffOn.pi (fun _ _ => uniqueDiffOn_Icc zero_lt_one)

lemma tile_mem_nhds {x : BoxSpace N} (hx : x ∈ box) : (tile : Set (BoxSpace N)) ∈ 𝓝 x :=
  Filter.mem_of_superset (open_box.mem_nhds hx) box_tile

lemma box_mem_nhds {x : BoxSpace N} (hx : x ∈ box) : (box : Set (BoxSpace N)) ∈ 𝓝 x :=
  open_box.mem_nhds hx

/-- On the open cube, `dpart` is the ordinary partial derivative and is the derivative along the
coordinate line. -/
lemma hasDerivAt_line {v : BoxSpace N → ℝ} (hv : ContDiffOn ℝ 1 v tile) {x : BoxSpace N}
    (hx : x ∈ box) (j : Fin N) :
    HasDerivAt (fun s => v (Function.update x j s)) (dpart v j x) (x j) := by
  have hd : DifferentiableAt ℝ v x :=
    (hv.differentiableOn one_ne_zero x (box_tile hx)).differentiableAt (tile_mem_nhds hx)
  have h1 := hd.hasFDerivAt
  rw [← Function.update_eq_self j x] at h1
  have := h1.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))
  simp only [Function.update_eq_self] at this
  unfold dpart
  rw [fderivWithin_of_mem_nhds (tile_mem_nhds hx)]
  exact this

lemma dpart_eq_pd {v V : BoxSpace N → ℝ} (hv : ContDiffOn ℝ 1 v tile) (hV : EqOn v V box)
    {x : BoxSpace N} (hx : x ∈ box) (j : Fin N) : dpart v j x = pd V j x := by
  unfold pd
  have hcont : ContinuousAt (fun s => Function.update x j s) (x j) :=
    (continuous_const.update j continuous_id).continuousAt
  have hev : (fun s => v (Function.update x j s)) =ᶠ[𝓝 (x j)] fun s => V (Function.update x j s) := by
    have : (box : Set (BoxSpace N)) ∈ 𝓝 (Function.update x j (x j)) := by
      rw [Function.update_eq_self]; exact box_mem_nhds hx
    filter_upwards [hcont.preimage_mem_nhds this] with s hs using hV hs
  rw [← hev.deriv_eq]
  exact (hasDerivAt_line hv hx j).deriv.symm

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

lemma of_gate (hg : Gate v) (hV : ∃ V, SA ∅ V ∧ EqOn v V box) : SmoothSA v :=
  ⟨hg.smooth.of_le le_top, hV⟩

end SmoothSA

end Problem26.ThmZ
