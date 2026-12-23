module

public import Problem26.ThmZ.Charts
public import Problem26.ThmZ.JacSA
public import Problem26.ThmZ.Meas

/-!
# Reduction of the cube case to the one-chart lemma

`boxRep_of_oneChartGen : OneChartGen N → BoxRep N`, via `Rect.complete` applied to `(t, g)`.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo

theorem boxRep_of_oneChartGen {N : ℕ} (h1 : OneChartGen N) : BoxRep N := by
  intro t g C w₀ ht hg htC hw₀ hint
  obtain ⟨ι, _, τ, hcov, hP⟩ := Rect.complete N ![t, g] (by
    intro i
    fin_cases i
    · simpa using ht
    · simpa using hg)
  have := Fintype.ofFinite ι
  have key : ∀ w : ℝ, w₀ ≤ w →
      ((∫ y in box, t y ^ w * g y : ℝ) : ℂ) =
        ∑ k, ((∫ y in box, (t (τ k y)) ^ w * (|jac (τ k) y| * g (τ k y)) : ℝ) : ℂ) := by
    intro w hw
    rw [cover_integral_eq_sum hcov (integrableOn_rpow_mono open_box.measurableSet
      (sa_measurable ht) htC hw₀ hw hint), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    ext y
    ring
  refine (PeriodRep.sum (Finset.univ : Finset ι)
    (I := fun k w => ((∫ y in box, (t (τ k y)) ^ w * (|jac (τ k) y| * g (τ k y)) : ℝ) : ℂ))
    fun k _ => h1 _ _ C w₀ ?_ ?_ ?_ ?_ ?_ hw₀ ?_).congr fun w hw => (key w hw).symm
  · simpa [Function.comp_def] using (hP k).2 0
  · exact (hP k).1.abs.mul (by simpa [Function.comp_def] using (hP k).2 1)
  · exact fun y hy => htC _ (hcov.maps k hy)
  · exact ⟨fun y => t (τ k y), ht.comp (hcov.chart k).sa, fun _ _ => rfl⟩
  · obtain ⟨J, hJ, hEq⟩ := jac_sa_on_box (hcov.chart k)
    have hτ := (hcov.chart k).sa
    refine ⟨fun y => |J y| * g (τ k y), by sadef, fun y hy => ?_⟩
    simp only [hEq hy]
  · refine (cover_integrableOn_chart hcov hint k).congr_fun (fun y _ => ?_)
      open_box.measurableSet
    ring

end Problem26.ThmZ
