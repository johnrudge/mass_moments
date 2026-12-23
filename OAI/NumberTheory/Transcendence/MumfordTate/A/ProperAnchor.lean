module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorAlgo
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.FrameEnum
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GeomAPI

/-! # Enumerating anchors -/

@[expose] public noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Deep Groups MumfordTate

/-- Searchable anchors: smooth projective terms and integral Betti frame. -/
structure ProperAnchor where
  cell : SCell ℚ
  i : ℤ
  d : ℕ
  frame : cell.obj.Frames (algebraMap ℚ ℂ) i (Fin d)
  terms (j) : Smooth (cell.obj.X j).π ∧ IsProjective (cell.obj.X j).π
  integral : cell.obj.IntegralBasis _ _ frame.b


namespace ProperAnchor






abbrev idx (a : ProperAnchor) := Fin a.d ⊕ Unit





end ProperAnchor






end OAI.NumberTheory.Transcendence.Effective
