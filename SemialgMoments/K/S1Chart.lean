module

public import Problem26.S1.Chart
public import SemialgMoments.K.Base
public import SemialgMoments.K.RectReady
public import SemialgMoments.K.S1LogDeriv

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.S1.Chart`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.S1 Problem26
namespace SemialgMoments.K.S1

open OAI.NumberTheory.Transcendence Set Filter Topology
open_orig OAI.NumberTheory.Transcendence.Rect

variable {n N : ℕ}

/-- Hypotheses on the coordinates of a chart. -/
structure CoordReady (φ : BoxSpace N → Fin n → ℂ) : Prop where
  re (j : Fin n) : Ready (fun w => (φ w j).re)
  re1 (j : Fin n) : Ready (fun w => (φ w j).re - 1)
  im (j : Fin n) : Ready (fun w => (φ w j).im)

/-- Line derivative of a chart coordinate is bounded by the weight. -/
lemma coord_line {φ : BoxSpace N → Fin n → ℂ} (hφ : CoordReady φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ w ∈ (box : Set (BoxSpace N)), ∀ i, ε ≤ w i → ∀ j,
      ∃ v : ℂ, HasDerivAt (fun s => φ (Function.update w i s) j) v (w i) ∧
        ‖v‖ ≤ C * mw (φ w j) := by
  choose C1 hC1 h1 using fun j => ready_logderiv (hφ.re j) hε
  choose C2 hC2 h2 using fun j => ready_logderiv (hφ.re1 j) hε
  choose C3 hC3 h3 using fun j => ready_logderiv (hφ.im j) hε
  set C0 := ∑ j, (C1 j + C2 j + C3 j)
  have hle : ∀ j, C1 j ≤ C0 ∧ C2 j ≤ C0 ∧ C3 j ≤ C0 := by
    intro j
    have hj : C1 j + C2 j + C3 j ≤ C0 :=
      Finset.single_le_sum (f := fun j => C1 j + C2 j + C3 j)
        (fun k _ => by have := hC1 k; have := hC2 k; have := hC3 k; positivity)
        (Finset.mem_univ j)
    have := hC1 j; have := hC2 j; have := hC3 j
    exact ⟨by linarith, by linarith, by linarith⟩
  have hC00 : 0 ≤ C0 := Finset.sum_nonneg fun k _ => by
    have := hC1 k; have := hC2 k; have := hC3 k; positivity
  refine ⟨2 * C0, by positivity, fun w hw i hwi j => ?_⟩
  obtain ⟨α, hα, hαb⟩ := h1 j w hw i hwi
  obtain ⟨α', hα', hα'b⟩ := h2 j w hw i hwi
  obtain ⟨β, hβ, hβb⟩ := h3 j w hw i hwi
  have hαα' : α' = α := hα'.unique (hα.sub_const 1)
  rw [hαα'] at hα'b
  refine ⟨(α : ℂ) + (β : ℂ) * Complex.I, ?_, ?_⟩
  · have := hα.ofReal_comp.add (hβ.ofReal_comp.mul_const Complex.I)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [Complex.re_add_im]
  · have hn : ‖(α : ℂ) + (β : ℂ) * Complex.I‖ ≤ |α| + |β| := by
      refine (norm_add_le _ _).trans ?_
      simp [Complex.norm_real]
    set z := φ w j
    have hA : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hB : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hA1 : |z.re - 1| ≤ ‖1 - z‖ := by
      have := Complex.abs_re_le_norm (1 - z)
      simp only [Complex.sub_re, Complex.one_re] at this
      rwa [abs_sub_comm] at this
    have hB1 : |z.im| ≤ ‖1 - z‖ := by
      have := Complex.abs_im_le_norm (1 - z)
      simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this
      exact this
    obtain ⟨l1, l2, l3⟩ := hle j
    have e1 : |α| ≤ C0 * ‖z‖ :=
      hαb.trans (mul_le_mul l1 hA (abs_nonneg _) hC00)
    have e2 : |α| ≤ C0 * ‖1 - z‖ :=
      hα'b.trans (mul_le_mul l2 hA1 (abs_nonneg _) hC00)
    have e3 : |β| ≤ C0 * ‖z‖ := hβb.trans (mul_le_mul l3 hB (abs_nonneg _) hC00)
    have e4 : |β| ≤ C0 * ‖1 - z‖ := hβb.trans (mul_le_mul l3 hB1 (abs_nonneg _) hC00)
    refine hn.trans ?_
    unfold mw
    rcases le_total ‖z‖ ‖1 - z‖ with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

end SemialgMoments.K.S1
