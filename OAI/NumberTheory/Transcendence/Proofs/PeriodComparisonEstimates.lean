module

public import OAI.NumberTheory.Transcendence.Arith.CFT.NormCharacter
public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecNorm
public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.Transcendence.Arith.CFT.Lower
import OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity
import OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary
import OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Analytic.Order
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import OAI.NumberTheory.Transcendence.Geo.Analytic.Montel
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-! # Period Comparison Estimates -/

public section

theorem OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.{«u»} :=
  @OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory.{«u»}

theorem OAI.NumberTheory.Transcendence.Arith.CFT.NormBound.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.NormBound :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.NormBound.assemblyStep

theorem OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.CFT.NormBound.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux.assemblyStep

theorem OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity.assembled :
    OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity :=
  @OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.assembled.{0})
    (@OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.assembled)


