module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SchemeAPI

/-! # Basic effective algebraic geometry, including diagrams

We provide rules for `eff` to work with finite diagrams. `AGBasic`
collects the interfaces of the basic API.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

namespace DiagramEff

instance frameFunctorMk {J R : Type} [SmallCategory J] [CommRing R]
    (X : J → SchFT R) (map) (h) (h') (j : J) [fr : AGFrame (X j)] :
    AGFrame ((CategoryTheory.Functor.mk X map h h').obj j) := fr

/-! ## Basic constructors -/

local macro "CTX " J:ident ppSpace R:ident ", " t:term : term =>
  `(ALL ($J:ident : Type) [SmallCategory $J] [ERep $J] [∀ i j : $J, ERep (i ⟶ j)]
        ($R:ident : Type) [CommRing $R] [ERep $R], $t)







/-! ## Precomposition -/




/-! ## Products -/



/-! ## Base change -/



local macro "CART " J:ident ppSpace R:ident ppSpace S:ident ppSpace
    F:ident ppSpace G:ident ", " t:term : term =>
  `(ALL ($J:ident : Type) [SmallCategory $J] [ERep $J]
        ($R:ident $S:ident : Type) [CommRing $R] [CommRing $S] [ERep $R]
        ($F:ident : $J ⥤ SchFT $R) [∀ i, AGFrame (Functor.obj $F i)]
        ($G:ident : $J ⥤ SchFT $S) [∀ i, AGFrame (Functor.obj $G i)], $t)










end DiagramEff




end OAI.NumberTheory.Transcendence.Effective
