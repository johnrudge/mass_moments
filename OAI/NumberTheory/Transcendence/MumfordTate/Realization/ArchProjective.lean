module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Smooth projective frames

The arch system is pure, with Hodge indices in the expected bounds.
-/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell.Frames

open Groups RSys

variable [Geo.Mixed] [MumfordTate.FrameMixed]
variable {k : Type} [Field k] {s : k →+* ℂ} {i : ℤ} {X : SchFT k}
  [Smooth X.π] [IsProjective X.π]
  {n : Type} [Fintype n] [DecidableEq n]
  (r : (single X).Frames s i n) (K : IntermediateField ℚ ℂ)

/-- Purity in the smooth projective case. -/
lemma arch_pure : (r.arch K).PureWeight id i := by
  apply pureWeight_of_W <;> rw [arch_W, W]
  · rw [projective_W_bot _ _ _ (by omega)]
    exact LinearMap.ker_eq_bot.mpr r.bijective_B.injective
  · rw [projective_W_top _ _ _ le_rfl, Submodule.comap_top]




end OAI.NumberTheory.Transcendence.Cell.Frames
