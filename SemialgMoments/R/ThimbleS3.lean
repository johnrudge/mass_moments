module

public import Problem26.Thimble.S3
public import SemialgMoments.R.Base
public import SemialgMoments.R.ThimbleClaims
public import SemialgMoments.R.ThimbleS3Core

/-! Real-parameter version (`SA univ` in place of `SA ∅`, real in place of rational or algebraic
coefficients) of the relevant part of `Problem26.Thimble.S3`. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence
open_orig Problem26.Thimble.S3 Problem26 Problem26.Thimble
namespace SemialgMoments.R.S3

open Set Topology Filter OAI.NumberTheory.Transcendence Geo MvPolynomial
open scoped unitInterval

variable {n : ℕ}

/-! ## The open cone is `SA Set.univ` -/

lemma sa_arg_lt {γ : ℝ} (hγ1 : -Real.pi < γ) (hγ2 : γ ≤ Real.pi) (hc : SA.Const Set.univ (Real.cos γ)) :
    SA Set.univ (fun w : ℂ => w ≠ 0 ∧ Complex.arg w < γ) := by
  have hc' : SA Set.univ (fun _ : ℂ => Real.cos γ) := SA.const hc
  by_cases h0 : 0 ≤ γ
  · have e : (fun w : ℂ => w ≠ 0 ∧ Complex.arg w < γ) =
        fun w => w ≠ 0 ∧ (w.im < 0 ∨ (0 ≤ w.im ∧ ‖w‖ * Real.cos γ < w.re)) := by
      funext w; apply propext
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, (arg_lt_iff_pos h0 hγ2 hw).mp h⟩,
        fun ⟨hw, h⟩ => ⟨hw, (arg_lt_iff_pos h0 hγ2 hw).mpr h⟩⟩
    rw [e]; sadef
  · push Not at h0
    have e : (fun w : ℂ => w ≠ 0 ∧ Complex.arg w < γ) =
        fun w => w ≠ 0 ∧ (w.im < 0 ∧ w.re < ‖w‖ * Real.cos γ) := by
      funext w; apply propext
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, (arg_lt_iff_neg h0 hγ1 hw).mp h⟩,
        fun ⟨hw, h⟩ => ⟨hw, (arg_lt_iff_neg h0 hγ1 hw).mpr h⟩⟩
    rw [e]; sadef

lemma sa_arg_le {γ : ℝ} (hγ1 : -Real.pi < γ) (hγ2 : γ ≤ Real.pi) (hc : SA.Const Set.univ (Real.cos γ)) :
    SA Set.univ (fun w : ℂ => w ≠ 0 ∧ Complex.arg w ≤ γ) := by
  have hc' : SA Set.univ (fun _ : ℂ => Real.cos γ) := SA.const hc
  by_cases h0 : 0 ≤ γ
  · have e : (fun w : ℂ => w ≠ 0 ∧ Complex.arg w ≤ γ) =
        fun w => w ≠ 0 ∧ (w.im < 0 ∨ (0 ≤ w.im ∧ ‖w‖ * Real.cos γ ≤ w.re)) := by
      funext w; apply propext
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, (arg_le_iff_pos h0 hγ2 hw).mp h⟩,
        fun ⟨hw, h⟩ => ⟨hw, (arg_le_iff_pos h0 hγ2 hw).mpr h⟩⟩
    rw [e]; sadef
  · push Not at h0
    have e : (fun w : ℂ => w ≠ 0 ∧ Complex.arg w ≤ γ) =
        fun w => w ≠ 0 ∧ (w.im < 0 ∧ w.re ≤ ‖w‖ * Real.cos γ) := by
      funext w; apply propext
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, (arg_le_iff_neg h0 hγ1 hw).mp h⟩,
        fun ⟨hw, h⟩ => ⟨hw, (arg_le_iff_neg h0 hγ1 hw).mpr h⟩⟩
    rw [e]; sadef

lemma const_cos {γ : ℝ} (h : Complex.exp (γ * Complex.I) ∈ Qb) : SA.Const Set.univ (Real.cos γ) := by
  have h1 : SA.Const Set.univ (Complex.exp (γ * Complex.I)) :=
    constC _
  have h2 := h1.re
  simpa only [Complex.exp_ofReal_mul_I_re] using h2

lemma sa_openCone {γ₁ γ₂ : ℝ} (h1 : -Real.pi < γ₁) (h12 : γ₁ < γ₂) (h2 : γ₂ ≤ Real.pi)
    (he1 : Complex.exp (γ₁ * Complex.I) ∈ Qb) (he2 : Complex.exp (γ₂ * Complex.I) ∈ Qb) :
    SA Set.univ (· ∈ openCone γ₁ γ₂) := by
  have hl := sa_arg_le h1 (h12.le.trans h2) (const_cos he1)
  have hr := sa_arg_lt (h1.trans h12) h2 (const_cos he2)
  have e : (· ∈ openCone γ₁ γ₂) =
      fun w : ℂ => (w ≠ 0 ∧ Complex.arg w < γ₂) ∧ ¬ (w ≠ 0 ∧ Complex.arg w ≤ γ₁) := by
    funext w; apply propext
    simp only [openCone, mem_ofPred_eq]
    constructor
    · rintro ⟨hw, ha, hb⟩; exact ⟨⟨hw, hb⟩, fun h => absurd h.2 (not_le.mpr ha)⟩
    · rintro ⟨⟨hw, hb⟩, h⟩; exact ⟨hw, not_le.mp fun h' => h ⟨hw, h'⟩, hb⟩
  rw [e]; sadef

/-! ## `f̃` and the compactified graph -/

lemma sa_Nn : SA Set.univ (Nn (n := n)) := by unfold Nn; sadef

lemma sa_Phi {f : MvPolynomial (Fin n) ℂ} (hf : ∀ d, (f.coeff d) ∈ Qb) : SA Set.univ (Phi f) := by
  have hev : SA Set.univ (fun z : Fin n → ℂ => eval z f) := S1.sa_eval_poly hf
  unfold Phi tl ev Nn; sadef

lemma sa_Pinv : SA Set.univ (Pinv (n := n)) := by unfold Pinv Nn; sadef

lemma sa_Gr {f : MvPolynomial (Fin n) ℂ} (hf : ∀ d, (f.coeff d) ∈ Qb) :
    SA Set.univ (· ∈ Gr f) := by
  have h := (sa_Phi hf).range
  have e : (· ∈ Gr f) = fun p => ∀ ε > (0:ℝ), ∃ q ∈ range (Phi f), dist p q < ε := by
    funext p; exact propext Metric.mem_closure_iff
  rw [e]; sadef

/-! ## The space `𝒢`, the triangulated family, the extension of `H` -/

section Ext

variable {X : Type} [TopologicalSpace X] [SACoord X] (U : Set X) (H : I × U → U)


lemma sa_Hext (hU : SA Set.univ (· ∈ U)) (hH : SA Set.univ H) :
    SA Set.univ (fun p : ℝ × X => Hext U H p.1 p.2) := by
  have hp : SA Set.univ (fun t : ℝ => projIcc (0:ℝ) 1 zero_le_one t) := by
    rw [SA.subtype_iff]; simp only [coe_projIcc]; sadef
  unfold Hext
  apply SA.dite_classical
  · exact hU.comp SA.self.snd
  · exact (hH.comp ((hp.comp SA.self.val.fst).prod_mk
      (SA.subtype_mk SA.self.val.snd fun y => y.2))).val
  · exact SA.self.val.snd

end Ext

/-! ## The contraction `G` -/

variable (f : MvPolynomial (Fin n) ℂ)

variable {f}

/-! ## Main theorem -/

end SemialgMoments.R.S3
