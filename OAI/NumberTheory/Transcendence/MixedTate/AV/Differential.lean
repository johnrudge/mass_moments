module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-!
# Differential of an algebraic group morphism
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H K : AGp S} {R : Type} [CommRing R]


section Differential

variable [IsLocalRing R] {s : S.pt R}














end Differential

section Complex

variable {s : S.pt ℂ}



end Complex

end OAI.NumberTheory.Transcendence.AGp
