module

public import SemialgMoments.New.Arcsine
public import SemialgMoments.New.Conseq3
public import SemialgMoments.New.Conseq1

/-!
# The arcsine law as a measure

The arcsine law on `[-2, 2]` is the law of `2 cos θ` with `θ` uniform on `[0, π]`.  Taking it as a
pushforward rather than through its density `1/(π√(4 - x²))` avoids an improper integral — the
density blows up at the endpoints — while describing the same measure.

`asMeasure` is that law.  As for the semicircle, it is a probability measure carried by `[-2, 2]`
and not carried by any finite set, so it satisfies the standing hypotheses of `prop3_1`.
-/

open MeasureTheory Set Filter Real
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The arcsine law on `[-2, 2]`: the law of `2 cos θ`, `θ` uniform on `[0, π]`. -/
def asMeasure : Measure ℝ :=
  Measure.map (fun θ => 2 * Real.cos θ) (ENNReal.ofReal (1 / π) • volume.restrict (Icc 0 π))

theorem measurable_twoCos : Measurable fun θ : ℝ => 2 * Real.cos θ := by fun_prop

theorem injOn_twoCos : InjOn (fun θ : ℝ => 2 * Real.cos θ) (Icc 0 π) := by
  intro a ha b hb hab
  exact Real.injOn_cos ha hb (by simpa using mul_left_cancel₀ (two_ne_zero) hab)

/-- Integration against `asMeasure`. -/
theorem integral_asMeasure (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂asMeasure = (1 / π) * ∫ θ in (0 : ℝ)..π, f (2 * Real.cos θ) := by
  have hpi : (0 : ℝ) ≤ π := Real.pi_pos.le
  rw [asMeasure, integral_map measurable_twoCos.aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le hpi, ← integral_Icc_eq_integral_Ioc, smul_eq_mul]

/-- `asMeasure` is carried by `[-2, 2]`. -/
theorem asMeasure_supp : asMeasure (Icc (-2 : ℝ) 2)ᶜ = 0 := by
  rw [asMeasure, Measure.map_apply measurable_twoCos measurableSet_Icc.compl]
  convert measure_empty (μ := ENNReal.ofReal (1 / π) • volume.restrict (Icc (0 : ℝ) π)) using 2
  ext θ
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
    iff_false, not_not]
  exact ⟨by nlinarith [Real.neg_one_le_cos θ], by nlinarith [Real.cos_le_one θ]⟩

instance : IsProbabilityMeasure asMeasure := by
  constructor
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [asMeasure, Measure.map_apply measurable_twoCos MeasurableSet.univ]
  rw [Set.preimage_univ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc]
  rw [sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  rw [one_div, inv_mul_cancel₀ hpi, ENNReal.ofReal_one]

/-- `asMeasure` is not carried by any finite set. -/
theorem asMeasure_not_atomic (F : Finset ℝ) : asMeasure (↑F : Set ℝ)ᶜ ≠ 0 := by
  have hfin : ((fun θ : ℝ => 2 * Real.cos θ) ⁻¹' (↑F : Set ℝ) ∩ Icc 0 π).Finite := by
    refine Set.Finite.of_finite_image ?_ (injOn_twoCos.mono Set.inter_subset_right)
    exact F.finite_toSet.subset (by
      rintro x ⟨θ, ⟨hθ, -⟩, rfl⟩
      exact hθ)
  have hF : asMeasure (↑F : Set ℝ) = 0 := by
    rw [asMeasure, Measure.map_apply measurable_twoCos F.finite_toSet.measurableSet,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply
        (measurable_twoCos F.finite_toSet.measurableSet), hfin.measure_zero, mul_zero]
  rw [measure_compl F.finite_toSet.measurableSet (by simp [hF]), hF, measure_univ, tsub_zero]
  exact one_ne_zero

/-- **The moments of `asMeasure`** are the constant terms `CT((z + z⁻¹)^m)`. -/
theorem asMeasure_moment (m : ℕ) :
    ((∫ x, x ^ m ∂asMeasure : ℝ) : ℂ)
      = ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) ^ m).coeff 0 := by
  rw [integral_asMeasure _ (by fun_prop), ← Arcsine.moment]
  exact Arcsine.moment_eq m

/-- **The arcsine measure is not the moment measure of a semialgebraic pair.** -/
theorem asMeasure_not_moment :
    ¬ ∃ P : SemialgPair, ∀ m, P.moment m = ((∫ x, x ^ m ∂asMeasure : ℝ) : ℂ) := by
  rintro ⟨P, hP⟩
  exact arcsine_not_moment ⟨P, fun m => (hP m).trans (asMeasure_moment m)⟩

end SemialgMoments
