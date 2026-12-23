module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.EffCube
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Punch

/-! # Effective punctured replacement -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective.CubeEff

open Cube


section

variable {ι : Type} [LinearOrder ι] [Fintype ι] [ERep ι] {J : Type*} [Category* J]
  (A : Cell J) [ERep A.ι]

instance (priority := low) {C : Type*} [Category* C] (F : J × Cube ι ⥤ C) :
    ERep (Cube.punch F A).ι := by unfold Cube.punch; infer_instance

instance {R : Type} [CommRing R] (F : J × Cube ι ⥤ SchFT R) [∀ x, AGFrame (F.obj x)] :
    CellRep (Cube.punch F A) := by unfold Cube.punch; infer_instance

instance {R : Type} [CommRing R] (F : J × Cube ι ⥤ SchFT R)
    [h : ∀ x, AGFrame (F.obj x)] : CellRep (A.map (Cube.center F)) where
  frame i := h (A.X i, Cube.empty)

end






section
end






end OAI.NumberTheory.Transcendence.Effective.CubeEff
