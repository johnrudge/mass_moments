module

public import Problem26.S1.Main
public import SemialgMoments.K.Base
public import SemialgMoments.K.S1OneChart
public import SemialgMoments.K.RectCert

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.S1.Main`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.S1 Problem26
namespace SemialgMoments.K.S1

open OAI.NumberTheory.Transcendence Set Filter Topology Geo
open_orig OAI.NumberTheory.Transcendence.Rect

variable {n : ℕ}

lemma sa_Zc : SA kk (Zc (n := n)) := by
  unfold Zc
  sadef

lemma sa_bnd : SA kk bnd := by
  unfold bnd
  sadef

lemma sa_tame : SA kk tame := by
  unfold tame
  sadef

end SemialgMoments.K.S1
