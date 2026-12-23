module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Boundary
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
public import Mathlib.Topology.Connected.PathConnected
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Frames
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp

/-!
# Compactly supported modular periods

The symbol is realized as a period of the cusp differential in
cohomology relative to the boundary.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry UpperHalfPlane Filter Topology TopologicalSpace Metric
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
open Analytic Betti Modular Form Cell

variable {M : ℕ} (S : CurveModel M)

abbrev pairCell := pair S.bd

abbrev H := S.pairCell.HB Qc ℂ 1

abbrev forget : S.H →ₗ[ℂ] (single S.X).HB Qc ℂ 1 :=
  pullB Qc ℂ 1 (inCone (singleMap S.bd))

local notation "b" => S.bd.an Qc
local notation "hb" => Geo.smoothAtAn Qc S.bd

attribute [local irreducible] Cell.coh Cx.Hom.H


/-- Read a relative class on smooth simplices. -/
def readSmooth : S.H →ₗ[ℂ] (relSmoothCochain ℂ b hb).H 1 :=
  { (relRestrictSmooth ℂ b hb).H 1 with
    map_smul' := (relRestrictSmooth_linear  b hb ℂ).H_smul } ∘ₗ
    (pairB Qc ℂ 1 S.bd).toLinearMap





/-! ### Paths and evaluations -/

variable (γ : SL(2,ℤ))










open Cx.fiber

private theorem ker_forget {x : S.H} (h : S.forget x = 0) :
    ∃ c, δ (pull ℂ b) (show (0:ℤ)+1=1 from rfl) c = pairB Qc ℂ 1 S.bd x := by
  apply ((les _).left _ _).mp
  change πH ℂ b 1 _ = 0
  unfold forget at h
  rw [πH_pairB, h, map_zero]

variable {γ}



end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
