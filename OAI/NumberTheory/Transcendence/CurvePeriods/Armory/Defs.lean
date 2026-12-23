module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Nilpotent.Basic
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Infinity

/-!
# Arms (paper 6)

Interface between the curve-theoretic source of comparisons, the loop gate, and
the arithmetic exchange proof. An `Arm` is a comparison equipped with a family
of elementary "loop actions", and additional modular data for transporting
sheet labels across embeddings.

Ultimately we need comparisons assembled by tensor products and sums. They
have loop actions coming from *a single factor each*, embedded in a bigger
matrix space; simultaneously we embed the modular position groups. To permit
a loop-gate proof independent of the precise details of the assembly, we give
the notion `Repeat` and ask for the gate for a primitive loop uniformly for
every `Repeat`.

Every construction, including the modular data, is made over a single base
number field `K`, enlarged at the outset to contain the fields for all the
relevant curves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open NumberField Arith
open scoped Matrix

/-! ## Repetition of an action -/

section
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]


namespace Repeat

variable {a : n → ℕ} {b : m → ℕ} {R S : Type} [CommRing R] [CommRing S]









end Repeat
end

/-! ## Arms -/

variable (K n : Type) [Field K] [Fintype n] [DecidableEq n]


variable {K n} {m : Type} [Fintype m] [DecidableEq m]





variable [NumberField K]





end OAI.NumberTheory.Transcendence.CurvePeriods
