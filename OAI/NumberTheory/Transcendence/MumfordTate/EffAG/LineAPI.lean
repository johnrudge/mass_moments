module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineAPI
public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs

/-! # Specifications: affine line, Gm, punctured lines -/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.Effective

open Curves

namespace LineEff



local macro "SOL " ι:ident ppSpace A:ident ", " t:term : term =>
  `(ALL (R $A:ident M : Type) [CommRing R] [CommRing $A] [CommRing M]
        [Algebra R $A] [ERep $A] [ERep M] ($ι:ident : R →+* M), $t)


end LineEff

@[implicit_reducible]
def globalA1 (R : Type) [CommRing R] : R[X] ≃+* Γ((A1 R).X, ⊤) :=
  Sp.global


namespace LineAPI
-- fraction for eff_obtain
end LineAPI

end OAI.NumberTheory.Transcendence.Effective
