module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ClosedSupport
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
public import OAI.NumberTheory.Transcendence.Geo.Point.Rational

/-!
# Uniformity over all points

Fix a motion and varying coefficient orders. On models, consider the
condition that over each geometric point of interest (here: over a
fixed-by-action strict center downstairs), the tube cohomology action
in a given degree is unipotent. The exponent and the scope in the
motion filter must be uniform, around the entire model.

We formulate this, introduce test objects, and give relative consequences
for proper maps, for use in our local uniformization argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform

open CategoryTheory Limits AlgebraicGeometry Filter

variable {B X Y Z T : Scheme.{0}}



namespace Setup









variable {p : X ⟶ B} {r k l : ℕ} {x : X.GeomPt}





lemma _root_.OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.finite_bound
    {I : Type*} [Finite I] {G : Type*} {l : Filter G} {P : I → ℕ → G → Prop}
    (h : ∀ i, ∃ k, ∀ᶠ g in l, P i k g) :
    ∃ k, ∀ᶠ g in l, ∀ i, ∃ m ≤ k, P i m g := by
  let := Fintype.ofFinite I
  choose m hm using h
  exact ⟨Finset.univ.sup m, (eventually_all.mpr hm).mono fun _ a i =>
    ⟨m i, Finset.le_sup (Finset.mem_univ i), a i⟩⟩





variable (S)


variable {S}







namespace Rel

variable {f : Y ⟶ X}






variable {i : ℤ}






variable [EtProperBaseChange.{1}] [EtLocalBC.{0}]



end Rel



variable {f : Y ⟶ X} {y : Y.GeomPt}











namespace Rel



variable [EtProperBaseChange.{1}] [EtLocalBC.{0}]


end Rel


variable [EtProperBaseChange.{1}] [EtLocalBC.{0}]



end Setup

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform
