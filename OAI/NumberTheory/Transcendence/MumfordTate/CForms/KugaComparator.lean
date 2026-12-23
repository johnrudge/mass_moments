module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model
public import OAI.NumberTheory.Transcendence.Geo.Point.Power
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameRule
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

open Groups Matrix MixedTate.Elliptic

variable {M n : ℕ}


/-- Degree index. -/
abbrev middle (n : ℕ) : ℤ := (n+1 : ℕ)


namespace Space







variable {ι : Type} [DecidableEq ι] [Fintype ι]



open Arith.Local Filter



end Space


end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga
