module

public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model
public import OAI.NumberTheory.Transcendence.Geo.An.IFT
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.LSeries.Basic
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import Mathlib.Topology.Connected.PathConnected
public import OAI.NumberTheory.Transcendence.Geo.Point.Power
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.PD.An
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The boundary of a modular curve model -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

variable {M : ℕ} (S : CurveModel M)

instance : IsProper S.X.π := IsProjective.isProper _
instance : IsQuasiProjective S.X.π := IsProjective.isQuasiProjective _

/-- Boundary: reduced complement. -/
def BD : SchFT ℚ :=
  S.X.closedSub (.vanishingIdeal S.inc.hom.opensRange.compl)

def bd : S.BD ⟶ S.X :=
  S.X.closedImm (.vanishingIdeal S.inc.hom.opensRange.compl)



instance : IsReduced S.BD.X :=
  inferInstanceAs (IsReduced
    (Scheme.IdealSheafData.vanishingIdeal S.inc.hom.opensRange.compl).subscheme)

attribute [irreducible] bd BD







private theorem smooth_of_finite_an (X : SchFT ℚ) [IsReduced X.X]
    [Finite (X.pt Qc)] : Smooth X.π := by
  have := LocallyOfFiniteType.jacobsonSpace X.π
  have hd : DiscreteTopology X.X := JacobsonSpace.discreteTopology <|
    (Set.finite_range (fun p : X.pt Qc => p.val.support)).subset fun _ hx =>
      X.π.exists_geom_of_closed Qc hx
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  exact SetLike.coe_injective (by
    rw [← (isClosed_discrete (X.π.smoothLocus : Set X.X)).closure_eq]
    exact X.π.dense_smoothLocus_of_perfectField.closure_eq)





open CongruenceSubgroup



end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
