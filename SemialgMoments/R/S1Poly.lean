module

public import Problem26.S1.Poly
public import SemialgMoments.R.Base
public import SemialgMoments.R.S1Main

/-! Real-parameter version (`SA univ` in place of `SA ∅`, real in place of rational or algebraic
coefficients) of the relevant part of `Problem26.S1.Poly`. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence
open_orig Problem26.S1 Problem26
namespace SemialgMoments.R.S1

open OAI.NumberTheory.Transcendence Set Filter Topology Geo MvPolynomial

variable {n : ℕ}

lemma sa_eval_poly {f : MvPolynomial (Fin n) ℂ} (hf : ∀ d, (f.coeff d) ∈ Qb) :
    SA Set.univ (fun z : Fin n → ℂ => eval z f) :=
  SA.mv_eval f SA.self fun d => constC _

end SemialgMoments.R.S1
