module

public import Problem26.S4.Bridge
public import SemialgMoments.R.Base
public import SemialgMoments.R.S4Cov
public import SemialgMoments.R.ThimbleClaims

/-! Real-parameter version (`SA univ` in place of `SA ∅`, real in place of rational or algebraic
coefficients) of the relevant part of `Problem26.S4.Bridge`. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence Geo
open scoped ContDiff

open OAI.NumberTheory.Transcendence
open_orig Problem26.S4 Problem26
namespace SemialgMoments.R.S4

open_orig Problem26.Thimble

variable {n : ℕ}

/-! ### Generic linear-algebra / calculus helpers -/

/-! ### Time rescaling -/

/-! ### Realification -/

section Main

variable (f : MvPolynomial (Fin n) ℂ) (Q : (Fin (n + 1) → ℝ) → (Fin n → ℂ)) (X : ℂ → ℂ)

variable {f Q X}

end Main

end SemialgMoments.R.S4

open OAI.NumberTheory.Transcendence
open_orig Problem26.S4 Problem26
namespace SemialgMoments.R.S4

open_orig Problem26.Thimble

variable {n : ℕ}

lemma sa_ev' {f : MvPolynomial (Fin n) ℂ} (hf : QbarCoeffs f) : SA Set.univ (fun z => ev f z) :=
  SA.mv_eval f SA.self fun d => constC _

lemma sa_Rs (T : ℚ) : SA Set.univ (Rs (n := n) (T : ℝ)) := by
  refine SA.pi_iff.mpr fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Rs_apply, sc, Fin.cons_zero]
    sadef
  · simp only [Rs_apply, sc, Fin.cons_succ, Pi.one_apply, one_mul]
    exact SA.self.app _

end SemialgMoments.R.S4
