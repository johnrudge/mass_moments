module

public import SemialgMoments.New.Semicircle
public import SemialgMoments.New.Conseq3
public import SemialgMoments.New.Conseq1

/-!
# The semicircle law as a measure

`Semicircle.moment_eq` computes the semicircle moments as interval integrals.  `prop3_1` is
stated for a *measure* on `ℝ`.  This file
builds that measure,

  `scMeasure = √(4 - x²)/(2π) · 1_{[-2,2]} dx`,

shows it is a probability measure carried by `[-2, 2]` and not carried by any finite set — the two
standing hypotheses `hsupp` and `hna` — and identifies its moments with `semicircleMoment`.  So
the semicircle law is a genuine instance of the hypotheses of `prop3_1`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The semicircle law on `[-2, 2]`. -/
def scMeasure : Measure ℝ :=
  (volume.restrict (Icc (-2) 2)).withDensity fun x => ENNReal.ofReal (Semicircle.density x)

theorem density_nonneg (x : ℝ) : 0 ≤ Semicircle.density x := by
  rw [Semicircle.density]
  positivity

theorem continuous_density : Continuous Semicircle.density := by
  unfold Semicircle.density
  fun_prop

/-- Integration against `scMeasure` is integration against the density on `[-2, 2]`. -/
theorem integral_scMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂scMeasure = ∫ x in (-2 : ℝ)..2, f x * Semicircle.density x := by
  have hd : (fun x => ENNReal.ofReal (Semicircle.density x))
      = fun x => ((Real.toNNReal (Semicircle.density x) : ℝ≥0) : ℝ≥0∞) := rfl
  have hmeas : Measurable fun x => Real.toNNReal (Semicircle.density x) :=
    continuous_density.measurable.real_toNNReal
  rw [scMeasure, hd, integral_withDensity_eq_integral_smul hmeas,
    intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (density_nonneg x), smul_eq_mul]
  ring

/-- `scMeasure` is carried by `[-2, 2]` — the hypothesis `hsupp` of `prop3_1`. -/
theorem scMeasure_supp : scMeasure (Icc (-2 : ℝ) 2)ᶜ = 0 := by
  rw [scMeasure, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl]
  simp

theorem integral_density : (∫ x in (-2 : ℝ)..2, Semicircle.density x) = 1 := by
  have h := Semicircle.moment_even 0
  simp only [Nat.mul_zero, pow_zero, one_mul, catalan_zero, Nat.cast_one] at h
  exact h

instance : IsProbabilityMeasure scMeasure := by
  constructor
  have hint : Integrable Semicircle.density (volume.restrict (Icc (-2 : ℝ) 2)) :=
    (continuous_density.integrableOn_Icc (a := (-2 : ℝ)) (b := 2))
  rw [scMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => density_nonneg x)]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2), integral_density]
  simp

/-- `scMeasure` is not carried by any finite set — the hypothesis `hna` of `prop3_1`. -/
theorem scMeasure_not_atomic (F : Finset ℝ) : scMeasure (↑F : Set ℝ)ᶜ ≠ 0 := by
  have hvol : (volume.restrict (Icc (-2 : ℝ) 2)) (↑F : Set ℝ) = 0 := by
    rw [Measure.restrict_apply F.finite_toSet.measurableSet]
    exact measure_mono_null Set.inter_subset_left (F.finite_toSet.measure_zero volume)
  have hF : scMeasure (↑F : Set ℝ) = 0 :=
    withDensity_absolutelyContinuous _ _ hvol
  rw [measure_compl F.finite_toSet.measurableSet (by simp [hF]), hF,
    measure_univ, tsub_zero]
  exact one_ne_zero

/-- **The moments of `scMeasure`.** -/
theorem scMeasure_moment (m : ℕ) :
    ((∫ x, x ^ m ∂scMeasure : ℝ) : ℂ) = semicircleMoment m := by
  rw [integral_scMeasure]
  exact Semicircle.moment_eq m

/-- **The semicircle measure is not the moment measure of a semialgebraic pair.** -/
theorem scMeasure_not_moment :
    ¬ ∃ P : SemialgPair, ∀ m, P.moment m = ((∫ x, x ^ m ∂scMeasure : ℝ) : ℂ) := by
  rintro ⟨P, hP⟩
  exact semicircle_not_moment ⟨P, fun m => (hP m).trans (scMeasure_moment m)⟩

end SemialgMoments
