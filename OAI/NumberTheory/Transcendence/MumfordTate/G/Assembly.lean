module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import OAI.NumberTheory.Transcendence.Groups.VecSpan
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-! Assembly for comparison and rigidity. -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Deep G


theorem G.ReadyExists.assemblyStep [AbsoluteComparison] [ModelReady] : ReadyExists :=
  ⟨comparisonPP, ModelReady.ready _⟩



end OAI.NumberTheory.Transcendence.MumfordTate
