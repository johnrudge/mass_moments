module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Rep
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Embeds
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiData
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellMore
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Binders

/-!
# Effective algebraic de Rham

Interfaces for operations on `HD` and their inputs by forms.
Fields with effective embedding into algebraic numbers; enumerable
with decidable equality. All tasks uniform (even in the field).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

open Cell







end OAI.NumberTheory.Transcendence.Effective
