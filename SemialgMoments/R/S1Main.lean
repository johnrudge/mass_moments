module

public import Problem26.S1.Main
public import SemialgMoments.R.Base
public import SemialgMoments.R.S1OneChart
public import SemialgMoments.R.RectCert

/-! Real-parameter version (`SA univ` in place of `SA ∅`, real in place of rational or algebraic
coefficients) of the relevant part of `Problem26.S1.Main`. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence
open_orig Problem26.S1 Problem26
namespace SemialgMoments.R.S1

open OAI.NumberTheory.Transcendence Set Filter Topology Geo
open_orig OAI.NumberTheory.Transcendence.Rect

variable {n : ℕ}

lemma sa_Zc : SA Set.univ (Zc (n := n)) := by
  unfold Zc
  sadef

lemma sa_bnd : SA Set.univ bnd := by
  unfold bnd
  sadef

lemma sa_tame : SA Set.univ tame := by
  unfold tame
  sadef

end SemialgMoments.R.S1
