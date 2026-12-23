module

public import Problem26.ThmZ.Mono

/-!
# Notation and compactness facts for one chart

Integrand `mono (cexp a b w) y · Kf u v w y` on the open cube, with exponents `w·a + b`
(`a b` integer vectors) and `Kf u v w y = u(y)^w · v(y)`, `u > 0`, `v ≠ 0` continuous on the
closed cube; uniform bounds and uniform continuity of `Kf` on `[0,1] × tile`.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo

variable {N : ℕ}

/-- Exponent vector `w·a + b`. -/
def cexp (a b : Fin N → ℤ) (w : ℝ) : Fin N → ℝ := fun i => w * a i + b i

/-- `K w y = u(y)^w · v(y)`. -/
def Kf (u v : BoxSpace N → ℝ) (w : ℝ) (y : BoxSpace N) : ℝ := u y ^ w * v y

lemma compact_Icc_tile' : IsCompact (Icc (0:ℝ) 1 ×ˢ (tile : Set (BoxSpace N))) :=
  isCompact_Icc.prod compact_tile

section K

variable {u v : BoxSpace N → ℝ} (hu : ContinuousOn u tile) (hv : ContinuousOn v tile)
  (hpos : ∀ y ∈ tile, 0 < u y) (hne : ∀ y ∈ tile, v y ≠ 0)
include hu hv hpos

lemma Kf_cont : ContinuousOn (fun p : ℝ × BoxSpace N => Kf u v p.1 p.2) (Icc 0 1 ×ˢ tile) := by
  unfold Kf
  refine ContinuousOn.mul ?_ (hv.comp continuousOn_snd fun p hp => hp.2)
  exact (hu.comp continuousOn_snd fun p hp => hp.2).rpow continuousOn_fst
    fun p hp => .inl (hpos _ hp.2).ne'

lemma Kf_bound : ∃ M, 0 < M ∧ ∀ w ∈ Icc (0:ℝ) 1, ∀ y ∈ tile, |Kf u v w y| ≤ M := by
  obtain ⟨C, hC⟩ := (compact_Icc_tile' (N := N)).exists_bound_of_continuousOn
    (Kf_cont hu hv hpos)
  refine ⟨max C 1, by positivity, fun w hw y hy => ?_⟩
  exact (hC (w, y) ⟨hw, hy⟩).trans (le_max_left _ _)

include hne in
lemma Kf_lower : ∃ κ, 0 < κ ∧ ∀ w ∈ Icc (0:ℝ) 1, ∀ y ∈ tile, κ ≤ |Kf u v w y| := by
  have hne' : (Icc (0:ℝ) 1 ×ˢ (tile : Set (BoxSpace N))).Nonempty :=
    ⟨(0, fun _ => 0), ⟨by simp, by simp [mem_tile]⟩⟩
  obtain ⟨p, hp, hmin⟩ := (compact_Icc_tile' (N := N)).exists_isMinOn hne'
    (Kf_cont hu hv hpos).abs
  refine ⟨|Kf u v p.1 p.2|, ?_, fun w hw y hy => hmin (a := (w, y)) ⟨hw, hy⟩⟩
  exact abs_pos.mpr (mul_ne_zero (Real.rpow_pos_of_pos (hpos _ hp.2) _).ne' (hne _ hp.2))

lemma Kf_unif : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ w ∈ Icc (0:ℝ) 1, ∀ y ∈ tile, ∀ y' ∈ tile,
    dist y y' < δ → |Kf u v w y - Kf u v w y'| < ε := by
  intro ε hε
  have huc := (compact_Icc_tile' (N := N)).uniformContinuousOn_of_continuous (Kf_cont hu hv hpos)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ, hδ, fun w hw y hy y' hy' hd => ?_⟩
  have := h (w, y) ⟨hw, hy⟩ (w, y') ⟨hw, hy'⟩ (by simpa [Prod.dist_eq] using hd)
  simpa [Real.dist_eq] using this

omit hu hv in
lemma Kf_continuous_w {y : BoxSpace N} (hy : y ∈ tile) : Continuous (fun w => Kf u v w y) := by
  unfold Kf
  exact (Real.continuous_const_rpow (hpos y hy).ne').mul continuous_const

end K

end Problem26.ThmZ
