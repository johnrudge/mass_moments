module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiScheme
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCochain
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-! # More effective operations: wrappers, pullback Along

Wrappers at points: Unit, Single, Pair, Shift, connecting map.
Evaluation of H⁰; also pullback in cells along base change.

For the basic cochain operations (and continuous maps),
see `BettiCochain`; for complex points and probes, and the
Betti computation specs, see `BettiScheme`.

Typically use with `[AnSA] [CellAPI] [AG] [BettiCompute]`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective.BettiEff

open Betti

local instance repShiftIndices {C : Type*} [Category* C] (X : Cell C)
    [ERep X.ι] (s : ℤ) : ERep (X.shift s).ι :=
  inferInstanceAs (ERep X.ι)

local instance repShiftSpaces {C : Type*} [Category* C] (F : C ⥤ TopCat.{0})
    (X : Cell C) [∀ i, SACode (F.obj (X.X i))] (s : ℤ) :
    ∀ i, SACode (F.obj ((X.shift s).X i)) :=
  fun i => inferInstanceAs (SACode (F.obj (X.X i)))

local instance repSingleIndices {C : Type*} [Category* C] (X : C) :
    ERep (Cell.single X).ι :=
  inferInstanceAs (ERep Unit)

local instance repSingleSpaces {C : Type*} [Category* C] (F : C ⥤ TopCat.{0})
    (X : C) [SACode (F.obj X)] :
    ∀ i, SACode (F.obj ((Cell.single X).X i)) :=
  fun _ => inferInstanceAs (SACode (F.obj X))





-- Shortcut avoids a projection tower
-- (... unop (op ((cone f).X i))) in instance search.

/-! ## Wrappers at points -/

scoped macro "BAt " R:ident ppSpace s:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R] ($s:ident : (Sp $R).pt ℂ), $t)





/-! ## H⁰ -/

section
variable [ESABase]

@[effect] lemma point_eff :
    Can (BSpace X, ALL x : X, esaC x ⟶ₑ getE (point x)) := by
  unfold point
  eff



end



/-! ## Along a base change

A morphism of cells Along base change gives effective pullback if its
realization (as a morphism after base change in target) is
semialgebraic and the comparison transformation on vertices is
semialgebraic. Instance: the pullback on HB at compatible base points.
-/

section

open AlgebraicGeometry.SFT (baseChangeFunctor)

attribute [local implicit_reducible] SFT.baseChangeFunctor








end

end OAI.NumberTheory.Transcendence.Effective.BettiEff
