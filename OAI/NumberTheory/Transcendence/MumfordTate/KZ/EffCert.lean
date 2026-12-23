module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CertIntegral
public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring
public import OAI.NumberTheory.Transcendence.Geo.SA.EffSpace
public import OAI.NumberTheory.Transcendence.Eff.VectorSparse
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import OAI.NumberTheory.Transcendence.Eff.Finsets

/-!
# Effective reduction to cubes

Decide integrability and compute a sum of regular cube integrals by
searching rectilinearization certificates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open Geo Effective MeasureTheory

/-- Elementary operations on rational polynomial systems needed here. -/
class PolyAPI : Prop where
  enum : Can (INPUT n m, enumerate (Eqns n m))
  solution : Can (INPUT n m, INPUT p : Eqns n m,
    esa (fun z : BoxSpace n × BoxSpace m => PolyImplicit.Solution p z.1 z.2))

attribute [local effect] PolyAPI.solution

/-! ## Represent a leaf by its components -/

instance repLeaf (n) : ERep (Leaf n) where
  task l := getE l.m ∧ₑ getE l.p ∧ₑ esa l.y ∧ₑ getE l.row

@[effect] theorem leaf_proj : Can (ALL n, INPUT l : Leaf n,
    getE l.m ∧ₑ getE l.p ∧ₑ esa l.y ∧ₑ getE l.row) := by
  eff_intro n (l, h)
  eff_apply h

@[effect] theorem leaf_mk : Can (ALL n, INPUT m, INPUT p, SAINPUT y : BoxSpace n → BoxSpace m,
    INPUT i, getE (Leaf.mk m p y i)) := by
  eff_intro' n m p y i
  eff_rep
  dsimp
  eff





/-! ## Certificate checks -/







variable [PolyAPI]


/-! ## Enumerating certificates -/

abbrev ChartMap (n : ℕ) := SAMap (BoxSpace n) (BoxSpace n)
abbrev NamedLeaf (n : ℕ) := {l : Leaf n // SA ∅ l.y}


abbrev GoodCode (n : ℕ) := Σ k, (Fin k → ChartMap n) × (Fin k → NamedLeaf n)

variable {n : ℕ}

def GoodCode.maps (c : GoodCode n) (i : Fin c.1) : MapBox n := c.2.1 i
def GoodCode.leaves (c : GoodCode n) (i : Fin c.1) : Leaf n := c.2.2 i

def Success (f : BoxSpace n → ℝ) (c : GoodCode n) := Pass f c.maps c.leaves







/-! ## Enumerate periods -/


open KZ



end OAI.NumberTheory.Transcendence.Rect
