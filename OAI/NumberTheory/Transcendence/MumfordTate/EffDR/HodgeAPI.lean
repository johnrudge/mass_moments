module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.API
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge

/-! # Semidecision for the Hodge filtration -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar



end OAI.NumberTheory.Transcendence.Effective
