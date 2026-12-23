module

public import SemialgMoments.Et
public import Mathlib.Analysis.Complex.Liouville

/-!
# Uniform Taylor estimate for holomorphic maps of several variables

No several-variable Cauchy formula is needed: everything is done along complex lines.
-/

open Filter Topology Set Metric

@[expose] public section
noncomputable section

namespace SemialgMoments.EtS2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem one_var {g : ℂ → F} {R B : ℝ} (hR : 4 ≤ R) (_hB : 0 ≤ B)
    (hg : DifferentiableOn ℂ g (ball 0 (2 * R))) (hb : ∀ t ∈ ball (0 : ℂ) (2 * R), ‖g t‖ ≤ B) :
    ‖g 1 - g 0 - deriv g 0‖ ≤ 8 * B / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hd1 : ∀ t ∈ ball (0 : ℂ) R, ‖deriv g t‖ ≤ B / (R / 2) := by
    intro t ht
    have hsub : closedBall t (R / 2) ⊆ ball 0 (2 * R) := by
      intro y hy
      rw [mem_ball, dist_zero_right] at *
      rw [mem_closedBall, dist_eq_norm] at hy
      have := norm_le_insert' y t
      linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ ?_
    · exact (hg.mono (by rw [closure_ball _ (by linarith)]; exact hsub)).diffContOnCl
    · exact fun z hz => hb z (hsub (sphere_subset_closedBall hz))
  have hdo : DifferentiableOn ℂ (deriv g) (ball 0 (2 * R)) := hg.deriv isOpen_ball
  have hd2 : ∀ t ∈ closedBall (0 : ℂ) 1, ‖deriv (deriv g) t‖ ≤ 8 * B / R ^ 2 := by
    intro t ht
    have hsub : closedBall t (R / 4) ⊆ ball 0 R := by
      intro y hy
      rw [mem_ball, dist_zero_right]
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_closedBall, dist_zero_right] at ht
      have := norm_le_insert' y t
      linarith
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := deriv g) (c := t)
      (R := R / 4) (C := B / (R / 2)) (by linarith)
      ((hdo.mono (by
        rw [closure_ball _ (by linarith)]
        exact hsub.trans (ball_subset_ball (by linarith)))).diffContOnCl)
      (fun z hz => hd1 z (hsub (sphere_subset_closedBall hz)))
    refine h.trans (le_of_eq ?_)
    field_simp; ring
  have hc : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall _ _
  have hin : ∀ t ∈ closedBall (0 : ℂ) 1, t ∈ ball (0 : ℂ) (2 * R) := fun t ht =>
    (closedBall_subset_ball (by linarith)) ht
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hC : 0 ≤ 8 * B / R ^ 2 := by positivity
  have hd3 : ∀ t ∈ closedBall (0 : ℂ) 1, ‖deriv g t - deriv g 0‖ ≤ 8 * B / R ^ 2 := by
    intro t ht
    have := hc.norm_image_sub_le_of_norm_deriv_le (f := deriv g)
      (fun x hx => hdo.differentiableAt (isOpen_ball.mem_nhds (hin x hx))) hd2 h0 ht
    refine this.trans ?_
    rw [mem_closedBall, dist_zero_right] at ht
    rw [sub_zero]
    nlinarith [norm_nonneg t]
  have hder : ∀ t ∈ closedBall (0 : ℂ) 1,
      HasDerivAt (fun t => g t - t • deriv g 0) (deriv g t - deriv g 0) t := by
    intro t ht
    have h2 := (hg.differentiableAt (isOpen_ball.mem_nhds (hin t ht))).hasDerivAt
    have h3 := h2.sub ((hasDerivAt_id t).smul_const (deriv g 0))
    rw [one_smul] at h3
    exact h3
  have := hc.norm_image_sub_le_of_norm_deriv_le (f := fun t => g t - t • deriv g 0)
    (C := 8 * B / R ^ 2) (fun x hx => (hder x hx).differentiableAt)
    (fun x hx => by rw [(hder x hx).deriv]; exact hd3 x hx) h0 h1
  simp only [one_smul, zero_smul, sub_zero, norm_one, mul_one] at this
  convert this using 2
  abel

variable {N : ℕ} {f : (Fin N → ℂ) → F} {O : Set (Fin N → ℂ)}

/-- Uniform quadratic estimate on a compact set. -/
theorem unif_quad (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) {M : Set (Fin N → ℂ)}
    (hM : IsCompact M) (hMO : M ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ η > 0, ∀ Z ∈ M, ∀ v : Fin N → ℂ, ‖v‖ ≤ η →
      Z + v ∈ O ∧ ‖f (Z + v) - f Z - fderiv ℂ f Z v‖ ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨ρ, hρ, hρO⟩ := hM.exists_cthickening_subset_open hO hMO
  obtain ⟨B, hB⟩ := (hM.cthickening (r := ρ)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hρO)
  have hin : ∀ Z ∈ M, ∀ v : Fin N → ℂ, ‖v‖ ≤ ρ → Z + v ∈ cthickening ρ M := fun Z hZ v hv =>
    closedBall_subset_cthickening hZ ρ (by rw [mem_closedBall, dist_eq_norm]; simpa using hv)
  refine ⟨8 * |B| / (ρ / 2) ^ 2, by positivity, ρ / 8, by positivity, fun Z hZ v hv =>
    ⟨hρO (hin Z hZ v (by linarith)), ?_⟩⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have htv : ∀ t ∈ ball (0 : ℂ) (2 * (ρ / 2 / ‖v‖)), Z + t • v ∈ cthickening ρ M := by
    intro t ht
    refine hin Z hZ _ ?_
    rw [mem_ball, dist_zero_right] at ht
    rw [norm_smul]
    have : 2 * (ρ / 2 / ‖v‖) * ‖v‖ = ρ := by field_simp
    nlinarith
  have hda : ∀ t ∈ ball (0 : ℂ) (2 * (ρ / 2 / ‖v‖)),
      HasDerivAt (fun t : ℂ => f (Z + t • v)) (fderiv ℂ f (Z + t • v) v) t := by
    intro t ht
    have h1 := (hf.differentiableAt (hO.mem_nhds (hρO (htv t ht)))).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℂ => Z + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add Z
    exact h1.comp_hasDerivAt t h2
  have h := one_var (g := fun t : ℂ => f (Z + t • v)) (R := ρ / 2 / ‖v‖) (B := |B|)
    (by rw [le_div_iff₀ hvp]; linarith) (abs_nonneg _)
    (fun t ht => (hda t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hB _ (htv t ht)).trans (le_abs_self B))
  have h0 := (hda 0 (by simp; positivity)).deriv
  simp only [zero_smul, add_zero, one_smul] at h h0
  rw [h0] at h
  refine h.trans (le_of_eq ?_)
  field_simp

/-- The derivative in a fixed direction is continuous. -/
theorem continuousOn_fderiv (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) (v : Fin N → ℂ) :
    ContinuousOn (fun Z => fderiv ℂ f Z v) O := by
  intro Z hZ
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hZ)
  suffices h : ContinuousOn (fun Z => fderiv ℂ f Z v) (closedBall Z r) from
    (h.continuousAt (closedBall_mem_nhds Z hr)).continuousWithinAt
  obtain ⟨C, hC, η, hη, hq⟩ := unif_quad hO hf (isCompact_closedBall Z r) hrO
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  set s : ℝ := min (η / (‖v‖ + 1)) (ε / (2 * (C * ‖v‖ ^ 2 + 1))) with hs
  have hs0 : 0 < s := by
    refine lt_min (by positivity) (by positivity)
  have hsv : ‖(s : ℂ) • v‖ ≤ η := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have h1 : s ≤ η / (‖v‖ + 1) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨fun Y => (s : ℂ)⁻¹ • (f (Y + (s : ℂ) • v) - f Y), ?_, fun Y hY => hεu ?_⟩
  · refine continuousOn_const.smul (ContinuousOn.sub ?_ (hf.continuousOn.mono hrO))
    exact hf.continuousOn.comp (by fun_prop) fun Y hY => (hq Y hY _ hsv).1
  · have h1 := (hq Y hY _ hsv).2
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    rw [dist_comm, dist_eq_norm]
    have e : (s : ℂ)⁻¹ • (f (Y + (s : ℂ) • v) - f Y) - fderiv ℂ f Y v =
        (s : ℂ)⁻¹ • (f (Y + (s : ℂ) • v) - f Y - fderiv ℂ f Y ((s : ℂ) • v)) := by
      rw [map_smul, smul_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hsc, one_smul]
    rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at h1
    have h2 : s ≤ ε / (2 * (C * ‖v‖ ^ 2 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : s⁻¹ * (C * (s * ‖v‖) ^ 2) = s * (C * ‖v‖ ^ 2) := by field_simp
    calc _ ≤ s⁻¹ * (C * (s * ‖v‖) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = s * (C * ‖v‖ ^ 2) := h3
      _ < ε := by nlinarith

end SemialgMoments.EtS2

end
