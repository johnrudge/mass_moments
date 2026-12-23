module

public import OAI.NumberTheory.Transcendence.Eff.Tactic
public import OAI.NumberTheory.Transcendence.MumfordTate.M.StageCell
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Ncf
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellMore
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Probe
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Stage
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Effective data for stages

Interface between the effective AG of measuring lines and the unified
certificate search.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M

/-- Frames for effective measurement geometry. -/
class StageRep (S : Stage) where
  [idx : ERep S.ι]
  [frame : NcfFrame S.C]
  simple : SimpleIndex S.ι

attribute [implicit_reducible, instance] StageRep.idx StageRep.frame

/-- Displayed stage. -/
structure DStage where
  stage : Stage
  [rep : StageRep stage]

attribute [instance] DStage.rep



scoped macro "ESTAGE " S:ident ", " t:term : term =>
  `(ALL ($S:ident : Stage) [StageRep $S], stageData $S ⟶ₑ $t)


namespace StageEff




end StageEff

end OAI.NumberTheory.Transcendence.Effective
