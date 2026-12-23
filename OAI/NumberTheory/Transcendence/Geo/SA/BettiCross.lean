module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS

/-! # Effective cup and cross operations -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective.BettiEff
open Betti



local macro "CRing " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R], ringOps $R ⟶ₑ $t)

instance (priority := low) tensorRep {C : Type*} [Category* C] [MonoidalCategory C]
    (X Y : Cell C) [ERep X.ι] [ERep Y.ι] : ERep (X ⊗ Y).ι :=
  (inferInstance : ERep (X.ι × Y.ι))

section
variable [ESABase]







end



section
end



end OAI.NumberTheory.Transcendence.Effective.BettiEff
