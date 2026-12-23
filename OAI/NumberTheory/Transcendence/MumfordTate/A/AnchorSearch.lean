module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.ProperAnchor
public import OAI.NumberTheory.Transcendence.MumfordTate.A.PeriodLocus
public import OAI.NumberTheory.Transcendence.Groups.RSys.Extract
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block

/-! # Anchor search

Given period data on any geometric system, we can find a proper
anchor together with an extraction formula for the group action.
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Groups MumfordTate Deep
open scoped PeriodScope

namespace Anchor


/-- Supplied to an extraction test. -/
structure Extractor (n : Type) where
  anchor : ProperAnchor
  expr : TensorExpr
  left : Matrix n (expr.idx anchor.idx) ℚ
  right : Matrix (expr.idx anchor.idx) n ℚ

variable {K : IntermediateField ℚ ℂ} {n : Type}




variable [NumberField K] [DecidableEq n] [Fintype n]









/-- Effective binder for a geometric system with period data. -/
scoped macro "EGEO " pp:ident ppSpace K:ident ppSpace n:ident ppSpace X:ident ", "
    t:term : term =>
  `(ENF $K, EIX $n, ALL ($X:ident : Sys $K $n) (_ : Geometric $pp $K $X),
    getE ($X).P ⟶ₑ $t)

variable (pp : PP)



end Anchor

end OAI.NumberTheory.Transcendence.Effective
