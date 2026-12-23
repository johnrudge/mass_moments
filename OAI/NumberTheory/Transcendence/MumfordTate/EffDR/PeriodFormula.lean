module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
public import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellFrame
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
import OAI.NumberTheory.Transcendence.Geo.Betti.UCT
import OAI.NumberTheory.Transcendence.Geo.Betti.Admission
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Certifying periods by integration

Given a de Rham class on a cell, and a desired coordinate in a given
rational Betti basis, suppose:

* We represent the class by pulling to a smooth cell and giving global
  forms there, the pullback being injective on cohomology.
* The base field embeds to algebraic numbers under our complex embedding.

We can evaluate that period coordinate by integrating the forms over
a cycle of overconvergent semialgebraic simplices (no real parameters).
We can test the appropriateness of the cycle purely on rational Betti
cohomology.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Cell.PeriodFormula

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

attribute [local irreducible] Geo.toForm

open Betti Analytic Module Simplicial

variable {K : Type} [Field K]
  (A : Cell (SchFT K)) (σ : K →+* ℂ) (n : ℤ)

abbrev singDiag := singDiagram (SFT.anFunctor (Sp.pt σ))


abbrev full := SS.cellFrame A (singDiag σ)




variable {A σ n}




variable {X : Cell (SchFT K)} {ι : Type*}




variable {f : A ⟶ X} {b : Basis ι ℚ (X.HB (Sp.pt σ) ℚ n)} {j : ι}







end OAI.NumberTheory.Transcendence.Cell.PeriodFormula
