module

public import Problem26.S4.Cov
public import SemialgMoments.K.Base
public import SemialgMoments.K.S4SATame

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.S4.Cov`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open Set MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence Geo
open scoped ContDiff

open OAI.NumberTheory.Transcendence
open_orig Problem26.S4 Problem26
namespace SemialgMoments.K.S4

variable {d n N : ℕ}

/-- **Stokes for continuous `SA kk` maps and complex constant covectors.** -/
theorem stokesSA_cov {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (hsa : SA kk Φ)
    (hc : ContinuousOn Φ (Cube (n + 1))) {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a)
    (ℓ : Fin n → ((Fin N → ℝ) →L[ℝ] ℂ)) :
    ∫ u in Cube (n + 1), TintC Φ a ℓ u = bdry (FintC Φ a ℓ) := by
  have hT : FaceTame Φ := goodClass_sac.faceTame ⟨hsa, hc⟩
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  simp only [tintC_eq]
  rw [integral_finsetSum _ fun c _ =>
    (hT.1.2.some.integrableOn_tint hT.1.1 ha1 c).const_mul _]
  have : FintC Φ a ℓ = fun i ε y =>
      ∑ c : Fin n → Fin N, (∏ j, ℓ j (Pi.single (c j) 1)) * Fint Φ a c i ε y := by
    funext i ε y; exact fintC_eq Φ a ℓ i ε y
  rw [this, bdry_sum _ fun c _ i ε hε =>
    (integrableOn_fint (hT.2 i ε hε) ha1.continuous c).const_mul _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, stokesSA hsa hc ha c, bdry_const_mul]

end SemialgMoments.K.S4
