module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellMore
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Binders
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Eff.ModuleDefs
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-! # Interface for integral basis algorithms on cells -/

@[expose] public section

open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.Effective

local macro "BASE " R:ident ppSpace s:ident ", " t:term : term =>
  `(ERING $R, ALL $s:ident : (Sp $R).pt ℂ,
      (INPUT x, esaC (Scheme.pt.toRingHom $s x)) ⟶ₑ $t)



end OAI.NumberTheory.Transcendence.Effective
