module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Prepared
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.StageSpec
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull

/-! # Enumeration of prepared setups -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M Betti


scoped macro "ESETUP " S:ident ", " t:term : term =>
  `(ALL ($S:ident : Setup) [StageRep ($S).toStage], setupData $S ⟶ₑ $t)

/-- Displayed setup. -/
structure DSetup where
  obj : Setup
  [rep : StageRep obj.toStage]

attribute [instance] DSetup.rep





end OAI.NumberTheory.Transcendence.Effective
