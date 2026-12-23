module

public import OAI.NumberTheory.Transcendence.Geo.PD.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops
public import OAI.NumberTheory.Transcendence.Basic

/-! # Smooth connected curves over qbar and compactifications

For work on Nori motives.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

abbrev qfiber : (Sp qbar).pt ℂ := Sp.pt (algebraMap qbar ℂ)

/-- Smooth connected curve. -/
structure IsCurve (U : SchFT qbar) : Prop where
  smooth : Smooth U.π
  dim (x : U.X) : U.π.rdim x = 1
  conn : PathConnectedSpace (U.pt qfiber)

/-- Smooth connected projective curve. -/
structure IsCompactCurve (X : SchFT qbar) : Prop extends IsCurve X where
  projective : IsProjective X.π


variable {U X : SchFT qbar} {I : Type} [Finite I]







end OAI.NumberTheory.Transcendence.MixedTate
