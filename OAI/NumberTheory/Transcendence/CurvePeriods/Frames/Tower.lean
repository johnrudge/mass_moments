module

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Local
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.Set.Card
public import OAI.NumberTheory.Transcendence.Shared.Compound
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Determinant
public import OAI.NumberTheory.Transcendence.Shared.Rank
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# An abstract tower of systems for frame transfer

The first step in our approach is not an *a priori* selection of
high-weight equations for the frames. Instead, short hulls at all
stages of a tower collectively determine an ideal. It vanishes at a
chosen rational point ('center') by the putative short vectors and
convergence. A component through that point supplies a sufficiently
large triangular test space; see `boundary_data` and `flag_estimate`.
This leads to a contradiction.

Here we formulate the specification of the tower that the frame
construction will build.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open MvPolynomial Submodule

variable {K : Type} [Field K] [NumberField K]
   {d : Type}



variable {σ : Type}

namespace Tower


namespace Hulls
variable {s : ℝ}







variable [Finite σ]


open Module


end Hulls
end Tower
end OAI.NumberTheory.Transcendence.CurvePeriods.Frames
