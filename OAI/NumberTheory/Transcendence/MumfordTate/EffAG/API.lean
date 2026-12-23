module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.DiagramAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GeomAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.LineAPI
public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Bridge from finite algebraic presentations -/

namespace AGAtlas

variable {R : Type} [CommRing R] [ERep R] {X Y : SchFT R}



end AGAtlas


/-! ## Summary -/





/-! ## Existence of inputs -/

lemma eff_of_enumerate {α : Sort*} [ERep α] (h : Can (enumerate α)) (x : α) : Eff x := by
  obtain ⟨_, _, hp, _, hf⟩ := h
  obtain ⟨n, ha⟩ := hp x
  exact ⟨_, hf n (natArg n) (natArg_out n) x ha⟩

namespace AG

variable {R : Type} [CommRing R] [IsNoetherianRing R] [ERep R]







end AG

end OAI.NumberTheory.Transcendence.Effective
