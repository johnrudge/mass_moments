module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeAlong
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Eff.Finsets
public import OAI.NumberTheory.Transcendence.Eff.VectorMap

/-! # Effectivity of cube operations and associated cells -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective.CubeEff

open Cube


local macro "INDEX " i:ident ", " b:term : term =>
  `(ALL ($i:ident : Type) [ERep $i], $b)






/-- Finite ordered set indexing a cube-cell. -/
scoped macro "AXES " i:ident ", " b:term : term =>
  `(ALL ($i:ident : Type) [LinearOrder $i] [Fintype $i] [ERep $i],
    finData $i ⟶ₑ decLeE $i ⟶ₑ $b)





section

variable (ι : Type) [LinearOrder ι] [Fintype ι] [ERep ι]

instance : ERep (Cube.baseCell ι).ι := inferInstanceAs (ERep (Cube ι))
instance : ERep (Cube.punctBase ι).ι := inferInstanceAs (ERep (Punct ι))

instance (priority := low) {C : Type*} [Category* C] (F : Cube ι ⥤ C) :
    ERep (Cube.cell F).ι := inferInstanceAs (ERep (Cube ι))
instance (priority := low) {C : Type*} [Category* C] (F : Cube ι ⥤ C) :
    ERep (Cube.punctCell F).ι := inferInstanceAs (ERep (Punct ι))

instance {R : Type} [CommRing R] (F : Cube ι ⥤ SchFT R) [∀ a, AGFrame (F.obj a)] :
    CellRep (Cube.punctCell F) where
  frame a := inferInstanceAs (AGFrame (F.obj a.val))

end




section
attribute [local irreducible] idxCellData
end





section
end








end OAI.NumberTheory.Transcendence.Effective.CubeEff
