module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SchemeAPI
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # Specifications: effective operations with subsets and subschemes

* Opens: enumeration, equality semidecision, constructing schemes, etc.
* Likewise for ideals (quasicoherent ideal sheaves)
* Constructible subsets: boolean operations, image, preimage
* Immersion tests etc.

Only semidecision in general. Likewise we are careful not to assert
operations like scheme-theoretic image or radical here.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Constructible sets -/

namespace PP

def CodesAC {R ι : Type} [CommRing R] (e : Expr R ι) (p : Pred R ι) : Prop :=
  ∀ ⦃B : Type⦄ [Field B] [IsAlgClosed B] (ρ : R →+* B) a, holds e ρ a ↔ p ρ a

end PP

section
variable {R : Type} [CommRing R]

namespace AGFrame

/-- On field-valued names, says whether the point is supported on the given subset. -/
def onSet (X : SchFT R) [AGFrame X] (s : Set X.X) : PP.Pred R (Vars X) :=
  fun A _ _ ρ a => ∃ x : X.X.pt A, X.π.pt x = Sp.pt ρ ∧ names a x ∧ x.support ∈ s

end AGFrame

variable [ERep R]

/-- Produce a formula, correct on algebraically closed fields. -/
def eppAC {ι : Type} [ERep ι] (p : PP.Pred R ι) : ETask :=
  FIND e, PP.CodesAC e p

/-- Data for a constructible set. -/
def setData (X : SchFT R) [AGFrame X] (s : Set X.X) : ETask :=
  -- The eta expansion keeps some details hidden from automation.
  ⟨(ensureE (Topology.IsConstructible s) (eppAC (AGFrame.onSet X s))).criterion⟩

end


namespace FullMapAPI
-- Priority low so if only mapData is required the simpler rule is preferred.
end FullMapAPI


namespace SubAPI


end SubAPI

/-! ## The underlying inclusions

Use e.g. `openData (X.openSub U) (U.ι ⁻¹ᵁ V)` to disambiguate
the ambient scheme. Or `getE ((X.openImm U).hom ⁻¹ᵁ V)`.
-/

namespace SubEff





end SubEff

end OAI.NumberTheory.Transcendence.Effective
