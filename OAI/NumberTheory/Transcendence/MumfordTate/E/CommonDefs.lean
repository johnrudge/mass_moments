module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Measure
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.GroupTheory.Index

/-!
# Interfaces from common rational monodromy

For a class of systems satisfying the geometric closure and measurement
hypotheses, §E's argument for the common rational group gives these two outputs.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups

/-- For use in section G. -/
def CommonTheorem : Prop :=
  ∀ (geo : GeoPred) (t : Sys ⊥ Unit), GeoClosed geo →
    M.Measures geo t M.trivialAppend → CommonEtAll geo



end OAI.NumberTheory.Transcendence.MumfordTate.E
