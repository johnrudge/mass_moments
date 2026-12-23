module

public import Problem26.ThmZ.MonoUnitProof
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZReduce
public import SemialgMoments.K.ThmZTame
public import SemialgMoments.K.ThmZLogPeriod

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.MonoUnitProof`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo
open_orig OAI.NumberTheory.Transcendence.Rect

theorem monoUnit (N : ℕ) : MonoUnit N := by
  intro a b u v w₀ ha hgu hgv hpos hne hU hV hw₀ hint
  have hu : SmoothSA u := .of_gate hgu hU
  have hv : SmoothSA v := .of_gate hgv hV
  obtain ⟨p, hp, hmin⟩ := (compact_tile (n := N)).exists_isMinOn
    ⟨fun _ => 0, by simp [mem_tile]⟩ (Kf_continuousOn' hu hpos hv.continuousOn w₀).abs
  have hκ : 0 < |Kf u v w₀ p| :=
    abs_pos.mpr (mul_ne_zero (Real.rpow_pos_of_pos (hpos _ hp) _).ne' (hne _ hp))
  have hexp : ∀ i, -1 < w₀ * a i + b i := fun i =>
    neg_one_lt_of_integrableOn hκ (fun y hy => hmin (box_tile hy)) hint i
  exact jint_rep (tameClaim logPeriodClaim N) _ a b u v w₀ rfl ha hu hv hpos hw₀ hexp

end SemialgMoments.K.ThmZ
