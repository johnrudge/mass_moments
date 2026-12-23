module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Analytic.Polynomial
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.H.Base
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.LinearAlgebra.Trace
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Geo.Kahler.GaugePolar
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgFamilySpec
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
public import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
public import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEtLisse
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-!
# Shafarevich finiteness mechanism for complete intersections

The arithmetic step for the formats without exceptions. Given an
infinite sequence over a number field with common inertia and trace
constraints:

* take markings with common form matrix (over the complex numbers
  we have a connected family);
* get corresponding realization systems with common polarization data;
* by arithmetic systems finiteness, pass to a subsequence with
  polarized integral systems isomorphic;
* over the complex numbers, repetition up to projective equivalence,
  and moreover with the matching realized;
* such an equivalence descends to the number field.
-/

noncomputable section

open AlgebraicGeometry Matrix Filter

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI
open Groups Cell


variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {n : Type} [DecidableEq n] [Fintype n]

local notation "inc" => algebraMap K ℂ

namespace FullInput


section Mark

variable [Geo.Comparison]


variable {b : Matrix n n ℚ}
  {q : ℚ}




end Mark

open Arith


end FullInput

open Betti


end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
