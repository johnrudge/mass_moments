module

public import Problem26.ThmZ.Reduce
public import Problem26.ThmZ.Tame
public import Problem26.ThmZ.LogPeriod

/-!
# Proof of the one-chart lemma `MonoUnit N`

This follows Sections 7.1–7.4 of the paper. Gate units are `SmoothSA` (`Gate.smooth`); integrability
at `w₀` gives exponents `> -1` (`neg_one_lt_of_integrableOn`; paper, end of the proof of Lemma 7.1);
the integration-by-parts reduction `jint_rep` (paper, Lemma 7.3 and Proposition 7.6) brings
everything down to tame integrals, `tameClaim` (compare the paper, Lemma 7.5), whose Taylor
coefficients are periods by `logPeriodClaim` (paper, Lemma 7.4).
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo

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

end Problem26.ThmZ
