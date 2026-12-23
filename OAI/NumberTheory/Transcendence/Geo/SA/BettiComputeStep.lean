module

public import OAI.NumberTheory.Transcendence.Geo.SA.FrameCell
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import OAI.NumberTheory.Transcendence.Geo.Betti.Interior
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Free

/-! # Computing Betti cohomology of cells and spaces

We now specialize the cell dévissage and restriction-transfer
machinery to the semialgebraic test frame. To get a cell whose
realization acts on these tests, we use the category of spaces with
semialgebraic coordinates and semialgebraic maps.
We have to show a cell lifts to this category if given semialgebraic
presentation data of its realization. This doesn't require the
original ambient category to lift, and the lift itself is only needed
in correctness arguments, not algorithmically. We exploit faithfulness
of the functor forgetting down to topological spaces, and effectiveness
of the given differential.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open CategoryTheory Betti Geo
open scoped BettiEff

structure Obj where
  space : TopCat.{0}
  [coord : SACoord space]
  [code : SACode space]

attribute [instance] Obj.coord Obj.code

instance : Category Obj where
  Hom X Y := {f : C(X.space, Y.space) // SA ∅ f}
  id _ := ⟨.id _, SA.self⟩
  comp f g := ⟨g.val.comp f.val, g.property.comp f.property⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev forgetSpace : Obj ⥤ TopCat.{0} where
  obj := Obj.space
  map f := TopCat.ofHom f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forgetSpace.Faithful :=
  ⟨fun h => Subtype.ext (congrArg TopCat.Hom.hom h)⟩



variable [SATopology] [FreeAbAPI]






end OAI.NumberTheory.Transcendence.Effective.FramePerf

namespace OAI.NumberTheory.Transcendence.Effective
open Betti Geo FramePerf


end OAI.NumberTheory.Transcendence.Effective
