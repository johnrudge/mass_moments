module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoSpec
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import OAI.NumberTheory.Transcendence.Groups.Group.Equations
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.RingTheory.Localization.Integer
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.BaseDefs
public import Mathlib.Topology.Algebra.Group.Units
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Exhaust
public import OAI.NumberTheory.Transcendence.Groups.Representation.Weight
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Computability.Primrec.Basic
public import OAI.NumberTheory.Transcendence.Groups.Group.Word
public import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Matrix.Defs
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
public import OAI.NumberTheory.Transcendence.Groups.Motion.Power
public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
public import Mathlib.Topology.Instances.Matrix
public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
public import OAI.NumberTheory.Transcendence.Geo.SA.EffSpace
public import OAI.NumberTheory.Transcendence.Geo.SA.Points
public import OAI.NumberTheory.Transcendence.Eff.Approx

/-! # Computing groups and torsors via KZ fractions -/

public section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Groups MumfordTate

namespace PeriodScope

/-- Universal effective binder: any finite basis index type. -/
scoped macro "EIX " n:ident ", " t:term : term =>
  `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n], finData $n ⟶ₑ $t)

/-- Universal effective binder: any number field. -/
scoped macro "ENF " K:ident ", " t:term : term =>
  `(ALL ($K:ident : IntermediateField ℚ ℂ) [NumberField $K], nfData $K ⟶ₑ $t)

end PeriodScope

open scoped PeriodScope







namespace PeriodScope

/-- Effective binder: a system satisfying comparison conclusions,
with period matrix represented by KZ fractions. -/
scoped macro "EPER " K:ident ppSpace n:ident ppSpace X:ident ", " t:term : term =>
  `(ENF $K, EIX $n, ALL ($X:ident : Sys $K $n) (_ : ($X).ComparisonResults),
      getE ($X).P ⟶ₑ $t)

end PeriodScope





end OAI.NumberTheory.Transcendence.Effective
