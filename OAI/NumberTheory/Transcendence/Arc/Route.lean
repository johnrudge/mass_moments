module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Nilpotent.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalRel
public import OAI.NumberTheory.Transcendence.Curves.Paths.ProBetti
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs

/-!
# Multi-embedding route

Common setup for arcs physically realized by paths on the curve.
We specify frames at a number of complex embeddings, and a compatibility
of this setup with transition data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Curves Matrix KaehlerDifferential

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L} {n : ℕ}

def revLen (w : Word α n) : ℕ := n - w.val.length



namespace Family

variable [Finite α] [DecidableEq α]







namespace Route







end Route
end Family
end OAI.NumberTheory.Transcendence.Arc
