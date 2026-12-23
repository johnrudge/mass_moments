module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Cauchy–Riemann operator `∂/∂s̄` (Mathlib only)

For `X : ℂ → ℂ` (viewed as a map of real vector spaces), `∂X/∂s̄ = ½ (∂_x X + i ∂_y X)`, with
`∂_x X = DX(1)`, `∂_y X = DX(i)`, `DX = fderiv ℝ X`. `X` is holomorphic at `s` iff it is
real-differentiable there and `dbar X s = 0`.
-/

@[expose] public section

namespace Problem26

/-- `dbar X s = ∂X/∂s̄ (s) = (DX(s)(1) + i · DX(s)(i)) / 2`, `DX = fderiv ℝ X`. -/
noncomputable def dbar (X : ℂ → ℂ) (s : ℂ) : ℂ :=
  (fderiv ℝ X s 1 + Complex.I * fderiv ℝ X s Complex.I) / 2

/-- `X` is a test function on `V`: smooth, compactly supported, `tsupport X ⊆ V`. -/
def IsTestFn (V : Set ℂ) (X : ℂ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) X ∧ HasCompactSupport X ∧ tsupport X ⊆ V

end Problem26

end
