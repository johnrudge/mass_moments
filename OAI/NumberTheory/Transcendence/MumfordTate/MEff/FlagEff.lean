module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Flag
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import OAI.NumberTheory.Transcendence.Geo.SA.EffBasic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import OAI.NumberTheory.Transcendence.Eff.Finsets

/-! # Algorithm rules for the three-block flag -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

open Matrix MumfordTate.M

/-- Dimensions of a probe. -/
scoped macro "EDIMS " xs:ident+ ", " t:term : term =>
  xs.foldrM (init := t) fun x t =>
    `(ALL ($x:ident : Type) [ERep $x] [Fintype $x] [DecidableEq $x],
      finData $x ⟶ₑ $t)

local macro "VARS " xs:ident+ ", " t:term : term =>
  xs.foldrM (init := t) fun x t => `(ALL ($x:ident : Type) [ERep $x], $t)

private lemma good_iff {U F T R : Type} [CommRing R] [Fintype F]
    (A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) (b c : Matrix F F R)
    (s : R) (t : Matrix T T R) :
    IsGood A b c s t ↔
    (A.toBlocks₂₁ = 0 ∧ A.toBlocks₂₂.toBlocks₁₂ = 0) ∧
      (fblock A)ᵀ * c * fblock A = s • b ∧ tblock A = t :=
  ⟨fun ⟨⟨h,i⟩,j,k⟩ => ⟨⟨h,i⟩,j,k⟩, fun ⟨⟨h,i⟩,j,k⟩ => ⟨⟨h,i⟩,j,k⟩⟩



@[effect] lemma can_readVec :
    Can (VARS U F T R, INPUT x : (U ⊕ F ⊕ T) → R, getE (readVec x)) := by
  unfold readVec
  eff

@[effect] lemma can_fpart :
    Can (VARS U F T R, INPUT x : (U ⊕ F ⊕ T) → R, getE (fpart x)) := by
  unfold fpart
  eff


variable [ESABase]








end OAI.NumberTheory.Transcendence.Effective
