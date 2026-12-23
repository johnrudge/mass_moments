module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
public import OAI.NumberTheory.Transcendence.Fields.Core
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Velocity of a comparison system

Given an abstract derivation of ℂ, differentiate the period matrix.
We use the left logarithmic velocity, a matrix in Betti coordinates;
also the right logarithmic velocity, in de Rham coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)













variable {ι : Type*}



/-- Genericity on a class of systems over a subfield of algebraic numbers,
closed under sums. -/
structure Pred.IsGeneric (p : Pred K I) : Prop where
  alg : K ≤ qbar
  sum {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : RSys K I n} {Y : RSys K I m} : p X → p Y → p (X.sum Y)
  generic {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n} : p X → X.Generic

end OAI.NumberTheory.Transcendence.Groups.RSys
