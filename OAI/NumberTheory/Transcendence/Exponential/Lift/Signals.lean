module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Weyl
public import OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde
public import OAI.NumberTheory.Transcendence.Shared.JetMat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Positivity
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Spec
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import OAI.NumberTheory.Transcendence.Shared.ModCyc

/-!
# Two channels of central signals

At the center of the Heisenberg action use a vector of carriers
indexed by keys (position and j). An X-direction embeds the Y
column into these, keyed by a position and weighted by an argument.

* A complex linear functional on the center, using M and displacement
  data T, reads the displacement for interpolation.
* The finite pad reads a phase via another functional using M.
  Its covariance under a mode change uses exactly the `Seed.Rel` identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

set_option synthInstance.maxSize 1024


variable {R : Type*} [CommRing R]















scoped notation:max "castV[" R "] " x:max => (Int.castRingHom R ∘ x)


lemma cast_mulVec {a b : Type*} [Fintype a] (A : Matrix b a ℤ) (v : a → ℤ) :
    castV[R] (A *ᵥ v) = castZ[R] A *ᵥ castV[R] v :=
  funext ((Int.castRingHom R).map_mulVec A v)







/-! ### Finite pad -/














/-! ### Exact complex system -/




end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
