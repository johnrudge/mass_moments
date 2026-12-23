module

public import Problem26.S4.Tame

/-!
# S4: integrability of `Tint`, `Fint`, and the order-0 bound for tame maps
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace Problem26.S4

variable {d n N : ℕ}

lemma continuousOn_fderiv_comp {Φ : (Fin d → ℝ) → (Fin N → ℝ)} {s : Set (Fin d → ℝ)}
    (hΦ : ContinuousOn Φ s) {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ 1 a) (v : Fin N → ℝ) :
    ContinuousOn (fun u => fderiv ℝ a (Φ u) v) s :=
  ((ContinuousLinearMap.apply ℝ ℂ v).continuous.comp (ha.continuous_fderiv (by norm_num))).comp_continuousOn hΦ

namespace TameData

variable {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)}

lemma integrableOn_tint (D : TameData Φ) (hΦ : ContinuousOn Φ (Cube (n + 1)))
    {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ 1 a) (c : Fin n → Fin N) :
    IntegrableOn (Tint Φ a c) (Cube (n + 1)) := by
  unfold Tint
  refine integrable_finset_sum _ fun l _ => ?_
  exact IntegrableOn.continuousOn_mul (continuousOn_fderiv_comp hΦ ha _)
    (D.integrableOn_J _).ofReal (isCompact_cube _)

lemma tint_chart (D : TameData Φ) (k : D.ι) (a : (Fin N → ℝ) → ℂ) (c : Fin n → Fin N)
    {y : Fin (n + 1) → ℝ} (hy : y ∈ OCube (n + 1)) :
    Tint (D.ψ k) a c y = Tint Φ a c (D.τ k y) * ((fderiv ℝ (D.τ k) y).det : ℂ) := by
  simp only [Tint, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [D.J_chart k _ hy, ← (D.eq k hy)]
  push_cast
  simp only [Function.comp_apply]
  ring

lemma image_ψ_subset (D : TameData Φ) (hΦ : ContinuousOn Φ (Cube (n + 1))) (k : D.ι) :
    D.ψ k '' Cube (n + 1) ⊆ Φ '' Cube (n + 1) := by
  have hcl : IsClosed (Φ '' Cube (n + 1)) := ((isCompact_cube _).image_of_continuousOn hΦ).isClosed
  rw [cube_eq_closure] at hΦ ⊢
  have hψ : ContinuousOn (D.ψ k) (closure (OCube (n + 1))) := by
    rw [← cube_eq_closure]; exact (D.ψsmooth k).continuousOn
  refine (hψ.image_closure).trans (closure_minimal ?_ (by rw [← cube_eq_closure]; exact hcl))
  rintro _ ⟨y, hy, rfl⟩
  rw [← cube_eq_closure]
  exact ⟨D.τ k y, oCube_subset _ (D.maps k hy), D.eq k hy⟩

/-- **Order-0 bound** for a tame map: `‖∫ Tint Φ a c‖ ≤ M · sup_{Φ(cube)} ‖a‖`. -/
theorem bound (D : TameData Φ) (hΦ : ContinuousOn Φ (Cube (n + 1))) (c : Fin n → Fin N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : (Fin N → ℝ) → ℂ, ContDiff ℝ 1 a → ∀ A : ℝ,
      (∀ x ∈ Φ '' Cube (n + 1), ‖a x‖ ≤ A) → ‖∫ u in Cube (n + 1), Tint Φ a c u‖ ≤ M * A := by
  choose M hM0 hM using fun k => cube_bound (D.ψsmooth k) c
  choose s hs hs' using D.sign
  refine ⟨∑ k, M k, Finset.sum_nonneg fun k _ => hM0 k, fun a ha A hA => ?_⟩
  rw [D.integral_eq (D.integrableOn_tint hΦ ha c)]
  have hk : ∀ k, ∫ y in OCube (n + 1), |(fderiv ℝ (D.τ k) y).det| • Tint Φ a c (D.τ k y) =
      (s k : ℂ) * ∫ y in Cube (n + 1), Tint (D.ψ k) a c y := by
    intro k
    rw [← integral_const_mul, ← setIntegral_congr_set (oCube_ae_eq _)]
    refine setIntegral_congr_fun (isOpen_oCube _).measurableSet fun y hy => ?_
    simp only [hs' k y hy, D.tint_chart k a c hy, Complex.real_smul]
    push_cast
    ring
  simp only [hk, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  have hsk : ‖(s k : ℂ)‖ = 1 := by rcases hs k with h | h <;> simp [h]
  rw [hsk, one_mul]
  exact hM k a ha A fun x hx => hA x (D.image_ψ_subset hΦ k hx)

end TameData

end Problem26.S4
