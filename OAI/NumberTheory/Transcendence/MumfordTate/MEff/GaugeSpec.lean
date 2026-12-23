module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Vertex
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Defs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellDefs
public import OAI.NumberTheory.Transcendence.Eff.ModuleDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Binders

/-!
# Semidecision for universal gauge laws

Interface for exhaustive finite testing on gauges.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Module Matrix

namespace OAI.NumberTheory.Transcendence.Effective

variable {K : Type} [Field K] (s : K →+* ℂ)

/-- Displayed vertex; no simplicity required. -/
structure DGaugeVertex extends GaugeVertex s where
  [rep : CellRep X]
  [repIndex : ERep n]

attribute [instance] DGaugeVertex.rep DGaugeVertex.repIndex

namespace DGaugeVertex
variable {s}

@[implicit_reducible] def pack
    (X : Cell (SchFT K)) [r : CellRep X] (i : ℤ)
    {n : Type} [DecidableEq n] [Fintype n] [e : ERep n]
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) :
    DGaugeVertex s :=
  { toGaugeVertex := ⟨X, i, b⟩, rep := r, repIndex := e }

def Simple (v : DGaugeVertex s) : Prop :=
  SimpleIndex v.X.ι ∧ SimpleIndex v.n




def gl (v : DGaugeVertex s) (g : Gauge s) := g.gl v.X v.i v.b

end DGaugeVertex


end OAI.NumberTheory.Transcendence.Effective
