module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoSpec
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.MumfordTate.A.FrameEnum
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.Groups.RSys.Torsor
public import OAI.NumberTheory.Transcendence.Groups.RSys.HomGroup
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block

/-!
# Geometric system operations for search
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Deep MumfordTate Groups Matrix





namespace GeoSpace

scoped macro "SFIELD " K:ident ", " t:term : term =>
  `(ALL ($K:ident : IntermediateField ℚ ℂ) [NumberField $K], nfData $K ⟶ₑ $t)

scoped macro "SINDEX " ns:ident+ ", " t:term : term =>
  ns.foldrM (init := t) fun n t =>
    `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n],
      finData $n ⟶ₑ $t)

variable {pp : PP} {K : IntermediateField ℚ ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma closed : (GeometricAt pp K).TensorClosed :=
  RSys.Pred.tensorClosed_generate _







section
variable [NumberField K]



end

variable (pp)











local notation "cc" => algebraMap ℚ ℂ





end GeoSpace
end OAI.NumberTheory.Transcendence.Effective
