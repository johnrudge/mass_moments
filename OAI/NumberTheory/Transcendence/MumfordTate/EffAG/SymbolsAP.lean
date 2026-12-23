module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsReg

/-! # Symbolics and affine presentations

In particular we get the scheme data for explicit affine schemes, and
computations at symbolic points amount to evaluating coordinates.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame



/-! ## Spectrum of a presented extension -/

scoped macro "VIEWER " R:ident S:ident f:ident v:ident ", " t:term : term =>
  `(ER $R, ER $S, INPUT ($f:ident : $R →+* $S) ($v:ident : RingView $f), $t)



section
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {φ : R →+* S}



end



open MvPolynomial











/-! ## In particular, the spectrum of an AP -/






end OAI.NumberTheory.Transcendence.Effective.Symbolic
