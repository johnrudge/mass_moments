module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SubAPI
public import Mathlib.Algebra.Category.Ring.Basic

/-! # Specifications: regular functions and points

Regular functions have two interfaces:

* For sections use `getE s` (`s : Γ(X.X, U)`).
* For raw functions use `regData X U s`. Only depends on the restriction to U.

For points:

* For `x : X.pt s`, use `getE x`, with `getE s.hom` as a separate input.
  The whole type is enumerable.
* Or for `x : X.X.pt A`, use `pointData X x`, including the base point data.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-! ### Typed wrappers

For instance synthesis it's necessary to specify which `SchFT` to
use; `Γ(Sp R, ⊤)` itself doesn't say this.
-/

section
variable {R : Type} [CommRing R]

@[implicit_reducible]
def globalBase (R : Type) [CommRing R] : R ≃+* Γ((base (Sp R)).X, ⊤) :=
  Sp.global

@[implicit_reducible]
def topIso [IsNoetherianRing R] (X : SchFT R) (U : X.X.Opens) :
    Γ((X.openSub U).X, ⊤) ≅ Γ(X.X, U) :=
  U.topIso

def rawAgree (X : SchFT R) (U : X.X.Opens) (f g : X.X.Raw) : Prop :=
  ∀ x ∈ U, f x = g x
end


namespace RegAPI

-- adj is manual (potential loop with fullMapData).

end RegAPI

namespace RegEff


local macro "RAW " X:ident ppSpace U:ident ", " t:term : term =>
  `(ALL (R : Type) [CommRing R] [ERep R]
        ($X:ident : SchFT R) [AGFrame $X]
        ($U:ident : (SFT.X $X).Opens), $t)




end RegEff

/-! ## Point rules -/

namespace PointEff



end PointEff


namespace PointAPI

-- eval (the open may not be apparent) and ofName are manual.

end PointAPI

namespace PointEff







end PointEff

end OAI.NumberTheory.Transcendence.Effective
