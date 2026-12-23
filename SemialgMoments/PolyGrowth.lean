module

public import SemialgMoments.PolyThms

/-!
# Exponential growth for polynomials with arbitrary complex coefficients

`theorem_poly_ii` (paper, `thm:poly` (ii)) and `corollary_cubegrowth` (paper, `cor:cubegrowth`),
deduced from the growth theorem over `ℝ`, stated as `PolyGrowth`.
-/

open MeasureTheory Set Filter

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The growth theorem for polynomials on cubes with arbitrary complex coefficients. -/
def PolyGrowth : Prop :=
  ∀ {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ),
    limsupRoot (polyMoment f h) = 0 → ∃ m₀, ∀ m ≥ m₀, polyMoment f h m = 0

/-- The moments `M_m` grow at most exponentially. -/
theorem polyMoment_bound {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ m, ‖polyMoment f h m‖ ≤ C * R ^ m := by
  have h1 : ∀ i, ∃ B, ∀ x ∈ Icc (0 : Fin (n i) → ℝ) 1, ‖evR (f i) x‖ ≤ B := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (continuous_evR (f i)).continuousOn
  have h2 : ∀ i, ∃ B, ∀ x ∈ Icc (0 : Fin (n i) → ℝ) 1, ‖evR (h i) x‖ ≤ B := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (continuous_evR (h i)).continuousOn
  choose B hB using h1
  choose D hD using h2
  have hR : ∀ i, |B i| ≤ ∑ j, |B j| := fun i =>
    Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨∑ i, |D i| * volume.real (Icc (0 : Fin (n i) → ℝ) 1), ∑ i, |B i|,
    Finset.sum_nonneg fun i _ => by positivity, Finset.sum_nonneg fun i _ => by positivity,
    fun m => ?_⟩
  rw [polyMoment, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : Fin (n i) → ℝ) 1)
    (f := fun x => evR (f i) x ^ m * evR (h i) x) (C := (∑ i, |B i|) ^ m * |D i|)
    isCompact_Icc.measure_lt_top fun x hx => by
      rw [norm_mul, norm_pow]
      gcongr
      · exact ((hB i x hx).trans (le_abs_self _)).trans (hR i)
      · exact (hD i x hx).trans (le_abs_self _)
  refine h3.trans (le_of_eq ?_)
  ring

/-- **Theorem 1.9 (iii)**: if no `f_i` is zero and `M_m ≠ 0` for some `m ≥ 0`, then
`limsup |M_m|^{1/m} > 0`. -/
theorem theorem_poly_ii (hG : PolyGrowth) {r : ℕ} {n : Fin r → ℕ}
    (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ) (hf : ∀ i, f i ≠ 0)
    (hne : ∃ m, polyMoment f h m ≠ 0) : 0 < limsupRoot (polyMoment f h) := by
  obtain ⟨C, R, -, hR, hb⟩ := polyMoment_bound f h
  refine lt_of_le_of_ne (limsupRoot_nonneg hb hR) fun h0 => ?_
  obtain ⟨m, hm⟩ := hne
  exact hm (theorem_poly_i f h hf (hG f h h0.symm) m)

/-- **Theorem 1.9 (iii) for the cube**: `limsup |∫_{[0,1]^n} f^m|^{1/m} > 0` for every non-zero `f ∈ ℂ[x₁,…,xₙ]`. -/
theorem corollary_cubegrowth (hG : PolyGrowth) {n : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f ≠ 0) :
    0 < limsupRoot fun m => ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m := by
  have key : (fun m => ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m) =
      polyMoment (r := 1) (n := fun _ => n) (fun _ => f) (fun _ => 1) := by
    funext m
    simp only [polyMoment, Finset.univ_unique, Finset.sum_singleton, evR, map_one, mul_one]
  rw [key]
  refine theorem_poly_ii hG _ _ (fun _ => hf) ⟨0, ?_⟩
  rw [← congrFun key 0]
  simp [Measure.real, Real.volume_Icc_pi]

end SemialgMoments

end
