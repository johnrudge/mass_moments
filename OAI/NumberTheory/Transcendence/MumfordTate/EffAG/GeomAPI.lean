module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineAPI
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-! # Specifications: geometric tests

For schemes and morphisms over any effective noetherian ring, semidecide
properties including smoothness, étaleness, projectivity, relative strict
normal crossings.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

section
variable {X Y : Scheme.{0}} {ι : Type}

/-- Smoothness and the specified relative dimension. -/
def SmoothDim (f : X ⟶ Y) (n : ℕ) : Prop :=
  Smooth f ∧ ∀ x, f.rdim x = n

/-- Sections on U give smooth coordinates. -/
def CoordOn (f : X ⟶ Y) (U : X.Opens) (z : ι → Γ(X, U)) : Prop :=
  ∀ x (hx : x ∈ U), f.Coord x (fun i => X.germOs U x hx (z i))

/-- Sections on U give étale coordinates. -/
def ChartOn (f : X ⟶ Y) (U : X.Opens) (z : ι → Γ(X, U)) : Prop :=
  ∀ x (hx : x ∈ U), f.Chart x (fun i => X.germOs U x hx (z i))

end






namespace GeomEff






end GeomEff

end OAI.NumberTheory.Transcendence.Effective
