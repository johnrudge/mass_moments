module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate
public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist

/-!
# Alignment criterion for mixed Hodge comparison

Assuming the expected degrees of basis vectors *as inclusions* for weight and Hodge
filtrations, the system attached to a Tate triangular comparison matrix has the right
Deligne splitting. Applies just as well given one-sided inclusions on the dual, as in
iterated integrals from differential forms on punctured lines.
-/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace TMatrix













end TMatrix

end OAI.NumberTheory.Transcendence.MixedTate
