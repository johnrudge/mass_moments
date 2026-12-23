module

public import OAI.NumberTheory.Transcendence.Exponential.Probe.Basic
public import OAI.NumberTheory.Transcendence.Exponential.Braid.Mask
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import OAI.NumberTheory.Transcendence.Drive.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import OAI.NumberTheory.Transcendence.Arith.Often
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs

/-!
# Interface between geometry and gates

As in the circuit argument of P4, transport of positional periods gives two
simultaneous types of identities: complex (at scale) and finite (torsion).
Here we formulate just what is needed of those identities and their
Galois covariance to implement column instruction gates. This variant
takes a fixed integral excitation vector in carrier coordinates. It works
on ordinary monomials in the affine loop, using integral matrix
transport on the carrier (no rational idempotent needed at this stage).

In `NoLift`, `Seed` is the complex part (including the scale data), and
`Activates`, `Reference` and `Saves` are the finite part.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift

open Probe Drive PolyAction Arith Filter
open scoped Matrix


namespace Seed

variable {B : Board}




end Seed


end OAI.NumberTheory.Transcendence.Exponential.Lift
