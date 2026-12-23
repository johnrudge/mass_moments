module

public import Problem26.Thimble.Claims
public import Problem26.S1.Poly
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# S2: uniform first-order Taylor bound for a polynomial

`|f(z+w) - f(z) - Σ_j ∂_j f(z) w_j| ≤ ε |w|` for `|z| ≤ r`, `|w| ≤ η`.
-/

open MvPolynomial Filter Topology Set Metric

@[expose] public section
noncomputable section

namespace Problem26.Thimble.S2

variable {n : ℕ}

/-- The differential of `f` at `z`. -/
def dpoly (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ j, MvPolynomial.eval z (pderiv j f) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j

theorem dpoly_apply (f : MvPolynomial (Fin n) ℂ) (z w : Fin n → ℂ) :
    dpoly f z w = ∑ j, MvPolynomial.eval z (pderiv j f) * w j := by
  simp [dpoly]

theorem hasFDerivAt_ev (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    HasFDerivAt (fun y => ev f y) (dpoly f z) z :=
  Problem26.S1.hasPartials_poly f z

theorem continuous_dpoly (f : MvPolynomial (Fin n) ℂ) : Continuous (dpoly f) := by
  unfold dpoly
  refine continuous_finsetSum _ fun j _ => ?_
  exact (MvPolynomial.continuous_eval _).smul continuous_const

theorem unif_taylor (f : MvPolynomial (Fin n) ℂ) (r ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ z : Fin n → ℂ, ‖z‖ ≤ r → ∀ w : Fin n → ℂ, ‖w‖ ≤ η →
      ‖ev f (z + w) - ev f z - ∑ j, MvPolynomial.eval z (pderiv j f) * w j‖ ≤ ε * ‖w‖ := by
  have hK : IsCompact (closedBall (0 : Fin n → ℂ) (r + 1)) := isCompact_closedBall _ _
  have hU := hK.uniformContinuousOn_of_continuous (continuous_dpoly f).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hU
  obtain ⟨η₁, hη₁, hU⟩ := hU ε hε
  refine ⟨min (η₁ / 2) 1, by positivity, fun z hz w hw => ?_⟩
  set g : (Fin n → ℂ) → ℂ := fun y => ev f y - dpoly f z y with hg
  have hderiv : ∀ y ∈ closedBall z (min (η₁ / 2) 1),
      HasFDerivWithinAt g (dpoly f y - dpoly f z) (closedBall z (min (η₁ / 2) 1)) y :=
    fun y _ => ((hasFDerivAt_ev f y).sub (dpoly f z).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ y ∈ closedBall z (min (η₁ / 2) 1), ‖dpoly f y - dpoly f z‖ ≤ ε := by
    intro y hy
    rw [mem_closedBall] at hy
    have hz' : z ∈ closedBall (0 : Fin n → ℂ) (r + 1) := by
      rw [mem_closedBall, dist_zero_right]; linarith
    have hy' : y ∈ closedBall (0 : Fin n → ℂ) (r + 1) := by
      rw [mem_closedBall, dist_zero_right]
      have := norm_le_insert' y z
      rw [← dist_eq_norm] at this
      have : min (η₁ / 2) 1 ≤ 1 := min_le_right _ _
      linarith
    have hd : dist y z < η₁ := by
      have : min (η₁ / 2) 1 ≤ η₁ / 2 := min_le_left _ _
      linarith
    have := hU y hy' z hz' hd
    rw [dist_eq_norm] at this
    exact this.le
  have hmv := (convex_closedBall z (min (η₁ / 2) 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound (mem_closedBall_self (by positivity))
    (show z + w ∈ closedBall z (min (η₁ / 2) 1) by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hw)
  simp only [hg, add_sub_cancel_left, map_add] at hmv
  rw [← dpoly_apply]
  convert hmv using 2
  ring

end Problem26.Thimble.S2

end
