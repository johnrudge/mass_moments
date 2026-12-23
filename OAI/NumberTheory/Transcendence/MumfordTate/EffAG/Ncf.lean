module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Diagram
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Affine
public import OAI.NumberTheory.Transcendence.Eff.QuotDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkBeacon

/-!
# Data for a measuring line

Use `C : NcfLine J ι R`, `[NcfFrame C]`, `ncfData C`. Frames are provided
on all the spaces in play (`C.total.obj j` for the total spaces).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence

variable {J ι : Type} [SmallCategory J] [Fintype ι]
variable {R A : Type} [CommRing R] [CommRing A]

namespace MumfordTate.M

/-- Base curve of a measuring line. -/
@[implicit_reducible]
def LineGeometry.curve (L : LineGeometry R) : SchFT R :=
  ⟨L.S, L.s⟩

def LineGeometry.chartHom (L : LineGeometry R) (c : MeasuringChart L.s L.D) : A1 R ⟶ L.curve :=
  ⟨c.inc, c.over⟩

namespace NcfLine

variable (C : NcfLine J ι R)

/-- Total spaces, as schemes over the base ring. -/
@[implicit_reducible]
def total : J ⥤ SchFT R where
  obj j := (C.F.obj j).post C.s
  map f := SFT.Hom.post (C.F.map f) C.s
  map_id j := by rw [C.F.map_id]; rfl
  map_comp f g := by rw [C.F.map_comp]; rfl

def toCurve (j : J) : C.total.obj j ⟶ C.curve :=
  ⟨(C.F.obj j).π, rfl⟩

end NcfLine

end MumfordTate.M

namespace Effective
open MumfordTate.M

/-- Frames of the base and total spaces. -/
class NcfFrame (C : NcfLine J ι R) where
  [curve : AGFrame C.curve]
  [total : ∀ j, AGFrame (C.total.obj j)]

attribute [implicit_reducible, instance] NcfFrame.curve NcfFrame.total

/-- Displayed measuring line. -/
structure DNcfLine (J ι : Type) [SmallCategory J] [Fintype ι] (R : Type) [CommRing R] where
  obj : NcfLine J ι R
  [frame : NcfFrame obj]

attribute [instance] DNcfLine.frame

instance : Coe (DNcfLine J ι R) (NcfLine J ι R) := ⟨DNcfLine.obj⟩

section
variable [ERep R]



variable [ERep J] [∀ i j : J, ERep (i ⟶ j)] [ERep ι]



end

namespace AGFrame


end AGFrame

section
variable (C : NcfLine J ι R) [NcfFrame C] (u : Sp A ⟶ C.S) (j : J)



open AGFrame


end

end Effective

variable {α : Type} {r : ℕ}

namespace MumfordTate.M.Beacon

/-- Complement of a marking face. -/
def openFace {F : Cube α ⥤ SchFT R[X]} (b : Beacon F r) (i : Fin (r+2)) :
    (F.obj Cube.empty).X.Opens :=
  ⟨(b.face i)ᶜ, (b.closed i).isOpen_compl⟩

end MumfordTate.M.Beacon

namespace Effective
open MumfordTate.M


end Effective
end OAI.NumberTheory.Transcendence
