module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Effective cohomology of pairs on semialgebraic spaces

Computing relative cohomology, both in the form of the cell of a pair
and in the equivalent form as a map fiber.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.BettiRel

open Betti Geo Cell

variable (X Y : TopCat.{0}) (f : Y ⟶ X)

scoped instance [SACode X] [SACode Y] : ∀ i, SACode ((pair f).X i)
 | .inl _ => ‹SACode Y›
 | .inr _ => ‹SACode X›

scoped instance [SACoord X] [SACoord Y] : ∀ i, SACoord ((pair f).X i)
 | .inl _ => ‹SACoord Y›
 | .inr _ => ‹SACoord X›

abbrev onTop : TopCat.{0} ⥤ TopCat.{0} where
  obj x := x
  map f := f

local macro "TOP " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X t => `(ALL ($X:ident : TopCat.{0})
    [SACoord $X] [SACode $X], spaceData $X ⟶ₑ $t)

lemma pair_data [FreeAbAPI] :
    Can (TOP X Y, INPUT f : Y ⟶ X, cellSAData (pair f) onTop) := by
  eff_intro' X Y f
  eff_split
  · eff_change finData (Unit ⊕ Unit)
    eff
  eff_split
  · eff_intro i
    change Unit ⊕ Unit at i
    eff_destruct! i with [_] [_]
    · eff_change spaceData Y; eff
    · eff_change spaceData X; eff
  eff_split
  · eff_intro i
    change Unit ⊕ Unit at i
    eff_destruct! i with [_] [_]
    · eff_change getE (1 : ℤ); eff
    · eff_change getE (0 : ℤ); eff
  · eff_intro i j
    change Unit ⊕ Unit at i j
    eff_destruct! i with [_] [_] <;> eff_destruct! j with [_] [_]
    · eff_change esaZ onTop (-(0 : Y ⟶ℤ Y)); eff
    · eff_change esaZ onTop (FreeAbelianGroup.of f); eff
    · eff_change esaZ onTop (0 : X ⟶ℤ Y); eff
    · eff_change esaZ onTop (0 : X ⟶ℤ X); eff

open scoped BettiEff



section
attribute [local irreducible] cellSAData
attribute [scoped effect] pair_data
end

end OAI.NumberTheory.Transcendence.Effective.BettiRel
