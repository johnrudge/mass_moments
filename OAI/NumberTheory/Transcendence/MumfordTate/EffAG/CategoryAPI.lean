module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Binders
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-! # Specifications: effective categories

`CatAPI` gives operations on finite categories, and generic search
operations (isomorphisms and natural transformations) for categories of
the size of `SchFT R`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open CategoryTheory

/-! ## Prerequisites for generic search -/

/-- How to semitest whether two arrows certify an isomorphism. -/
def inverseTest {C : Type*} [Category* C] (X Y : C) [ERep (X ⟶ Y)] [ERep (Y ⟶ X)] :
    ETask :=
  INPUT (f : X ⟶ Y) (g : Y ⟶ X), semi (f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y)


namespace CatAPI
end CatAPI

end OAI.NumberTheory.Transcendence.Effective
