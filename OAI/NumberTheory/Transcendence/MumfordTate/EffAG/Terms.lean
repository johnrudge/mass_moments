module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Symbolic

/-! # Symbolic terms (ring elements)

A term is given by a graph: `x` is symbolically known if we can compute
equality to a formal variable. There is no requirement of an actual
polynomial term; e.g., given a unit we can compute its inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open PP

section
variable {R A : Type} [CommRing R] [CommRing A] [ERep R]
variable {ρ : R →+* A}





end









open MvPolynomial




/-! ## Quantifier rules for `eff`

Fresh variables are available symbolically. For convenience we provide
their computation in every extension; then the local hypothesis can apply
directly even under further binders.
-/








/-! ## Ring operations -/
















/-! ## More operations on symbolic tuples -/

-- Normalize function composition.



-- Normalize composition at element







end OAI.NumberTheory.Transcendence.Effective.Symbolic
