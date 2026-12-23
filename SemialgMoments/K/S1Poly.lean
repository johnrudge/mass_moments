module

public import Problem26.S1.Poly
public import SemialgMoments.K.Base
public import SemialgMoments.K.S1Main

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.S1.Poly`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.S1 Problem26
namespace SemialgMoments.K.S1

open OAI.NumberTheory.Transcendence Set Filter Topology Geo MvPolynomial

variable {n : ℕ}

lemma sa_eval_poly {f : MvPolynomial (Fin n) ℂ} (hf : ∀ d, (f.coeff d) ∈ Qb) :
    SA kk (fun z : Fin n → ℂ => eval z f) :=
  SA.mv_eval f SA.self fun d => mem_Qb.1 (hf d)

end SemialgMoments.K.S1
