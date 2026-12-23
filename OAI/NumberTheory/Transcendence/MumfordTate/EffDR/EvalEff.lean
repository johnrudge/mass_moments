module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.NForms
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmega
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Pin
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Fil
public import OAI.NumberTheory.Transcendence.Geo.Log.Eval
public import OAI.NumberTheory.Transcendence.Geo.Cx.BCSum
public import OAI.NumberTheory.Transcendence.Eff.Finsets
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Fin
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiData
public import OAI.NumberTheory.Transcendence.Deep.Tray.UnitsLog
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.API

/-!
# Effective evaluation on affine U

Given scheme data and semidecision of log membership of a global section
(in cases with injective prelog), compute on U of the global sections.
For a diagram of units-log spaces, effectively evaluate in ordinary
differential forms.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Effective Deep Deep.Period LogFam

namespace Evaluate

section
variable {I : Type} [SmallCategory I] {k : Type} [CommRing k]

class FiniteType (F : I ⥤ Families k) : Prop where
  sft (i : I) : IsSFT (F.obj i).π.hom

@[implicit_reducible]
def scheme (F : I ⥤ Families k) [FiniteType F] (i : I) : SchFT k :=
  @SFT.mk _ _ (F.obj i).π.hom (FiniteType.sft i)



variable (F : I ⥤ Families k)


variable [ERep k]





end

local macro "IDX " I:ident ", " t:term : term =>
  `(ALL ($I:ident : Type) [SmallCategory $I], $t)

local macro "FAM " I:ident ppSpace k:ident ppSpace F:ident ppSpace i:ident ", " t:term : term =>
  `(ALL ($F:ident : $I ⥤ Families $k) [Plan $F] ($i:ident : $I), $t)








section
end

section
variable {I : Type} [SmallCategory I] {k l : Type} [CommRing k] [CommRing l]
    (F : I ⥤ Families k) (G : I ⥤ Families l) (i j : I)



end

local macro "CHANGE " I:ident ppSpace k:ident ppSpace l:ident
    ppSpace F:ident ppSpace G:ident ppSpace i:ident ppSpace j:ident
    ppSpace f:ident ", " t:term : term =>
  `(IDX $I, ERING $k $l, FAM $I $k $F $i, FAM $I $l $G $j,
    schemeData (scheme $F $i) ⟶ₑ schemeData (scheme $G $j) ⟶ₑ
    ALL $f:ident : (Functor.obj $G $j).total ⟶ (Functor.obj $F $i).total,
      fullMapData (scheme $G $j) (scheme $F $i) (LogSch.Hom.hom $f) ⟶ₑ $t)






section
variable {I : Type} [SmallCategory I] {k : Type} [CommRing k] (X : I ⥤ SchFT k)



end


end Evaluate
end OAI.NumberTheory.Transcendence.IntegralSearch
