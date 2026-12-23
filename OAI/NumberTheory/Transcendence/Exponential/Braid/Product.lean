module

public import OAI.NumberTheory.Transcendence.Exponential.Braid.Spec
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
import OAI.NumberTheory.Transcendence.Exponential.Braid.Slip
import OAI.NumberTheory.Transcendence.Tensor.Price.Width
import OAI.NumberTheory.Transcendence.MatrixApprox.Coords

/-!
# Clean products

A clean product implements the gate in `Shape.run` by summing over paths
through two seams. The index data is a `Program`. Local factors are free.
This file:

* proves low price, following P4 §§13–14, for any such from a
  workspace/spine parametrization with the requisite capacity bounds;
* shows how such products, with free factors, approximate the output
  of circuits on gate pairs satisfying `CleanNear`. No size bounds on
  these free factors or on the low-rank error.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

open Shape MatrixApprox
open scoped Classical


variable {P : Shape} {s n : ℕ}

namespace Program






namespace Path



end Path



section Gate

variable {k k' : Type} [CommSemiring k] [CommSemiring k']






end Gate





/-! ## Pricing -/

open Tensor



section

variable {X : Type}



end



/-! ## Matrix products -/



end Program

variable {S : Type} [Fintype S]


end OAI.NumberTheory.Transcendence.Exponential.Braid
