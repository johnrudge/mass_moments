module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.Core
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Component
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Torsor
public import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTopology
public import OAI.NumberTheory.Transcendence.Groups.RSys.ProjTorsor
public import OAI.NumberTheory.Transcendence.Groups.Group.Equations
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField
public import OAI.NumberTheory.Transcendence.Groups.RSys.Transport
public import OAI.NumberTheory.Transcendence.Groups.BotTwist
public import OAI.NumberTheory.Transcendence.Groups.RSys.PolarRed
import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed

/-! Assembly: the Hodge-theoretic inputs to G. -/

namespace OAI.NumberTheory.Transcendence

open Groups MumfordTate Matrix


public lemma Groups.RSys.IsMHS.tateOnLines
    {K : IntermediateField ℚ ℂ} {I : Type*} {n : Type} [DecidableEq n] [Fintype n]
    {X : RSys K I n} {h : HT → I} (hx : X.IsMHS h) : X.TateOnLines h := by
  intro v hv _ hs
  obtain ⟨a, ha⟩ := hx.T_line hv hs
  exact ⟨a, RSys.mem_hodgePiece.mp ha⟩

namespace MumfordTate.G


public theorem CoreHodge.assemblyStep : CoreHodge where
  at_system hx := {
    exhausts := hx.exhausts
    defined_F := hx.defined_FdR 0
    line := hx.tateOnLines
    fixed := by
      intro v hv hw hf z
      rw [← hx.mhs_action]
      exact ((MHS.isHodge_iff_action (M := hx.mhs)).mp ⟨hv, hw, hf⟩).2 z
  }

end MumfordTate.G
end OAI.NumberTheory.Transcendence
