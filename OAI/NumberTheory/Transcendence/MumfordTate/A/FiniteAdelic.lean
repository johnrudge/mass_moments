module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ModTrans
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.ValMinAbs
public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
public import OAI.NumberTheory.Transcendence.Eff.Determinism
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.PeelCoh
public import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BettiSpec
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtAction
public import OAI.NumberTheory.Transcendence.MumfordTate.E.OrbitDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.IntegralEff

/-!
# Finite-image algorithm for the integral adelic representation

We produce cylinder algorithms and as a corollary the finite images themselves.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix Module

namespace OAI.NumberTheory.Transcendence.Effective.FiniteGal
open Cell Groups


scoped macro "GLDIM " n:ident ", " t:term : term =>
  `(ALL ($n:ident : Type) [Fintype $n] [DecidableEq $n] [ERep $n],
    finData $n ⟶ₑ $t)








scoped macro "QBASIS " X:ident ppSpace i:ident ppSpace n:ident ppSpace b:ident ", " t:term : term =>
  `(ECELL ℚ $X, INPUT $i:ident : ℤ, GLDIM $n,
    INPUT $b:ident : Basis $n ℚ (HB $X ptC ℚ $i),
      ALL _ : Cell.IntegralBasis $X ptC $i $b, $t)





end OAI.NumberTheory.Transcendence.Effective.FiniteGal
