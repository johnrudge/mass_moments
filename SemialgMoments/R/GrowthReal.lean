module

public import SemialgMoments.R.Geometry
public import SemialgMoments.R.Growth

/-!
# The growth theorem with real parameters, one-term form
-/

open MeasureTheory OAI.NumberTheory.Transcendence

@[expose] public section

namespace SemialgMoments

/-- **Growth theorem**, one-term form, for functions semialgebraic over `ℝ`
(all real parameters allowed). -/
theorem growth_nice_real {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ} (hf : Geo.SA Set.univ f)
    (hg : Geo.SA Set.univ g) (hb : ∀ x, ‖f x‖ ≤ R) (hi : Integrable g) (hM : SmallMom f g) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → mom f g m = 0 :=
  SemialgMoments.R.growth_nice SemialgMoments.R.thimbleThm ⟨hf, hg, hb, hi⟩ hM

end SemialgMoments

end
