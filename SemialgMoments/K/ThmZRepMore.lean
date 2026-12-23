module

public import Problem26.ThmZ.RepMore
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZRep

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.RepMore`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence Filter Topology Polynomial Set

namespace PeriodRep

variable {w₀ : ℝ} {I J : ℝ → ℂ}

lemma mul_ratpoly (P : ℚ[X]) (hI : PeriodRep w₀ I) :
    PeriodRep w₀ (fun w => (P.map (algebraMap ℚ ℂ)).eval (w : ℂ) * I w) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  refine ⟨D, fun w => (P.map (algebraMap ℚ ℂ)).eval (w : ℂ) * F w, hD,
    (analyticOnNhd_poly _ _).mul hFa, hFj.mul_poly (PeriodPoly.map_rat P), fun w hw => ?_⟩
  simp only
  rw [← hDF w hw]; ring

lemma div_ratpoly (P : ℚ[X]) (hP : ∀ w, w₀ ≤ w → (P.map (algebraMap ℚ ℂ)).eval (w : ℂ) ≠ 0)
    (hI : PeriodRep w₀ I) :
    PeriodRep w₀ (fun w => I w / (P.map (algebraMap ℚ ℂ)).eval (w : ℂ)) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hP w₀ le_rfl (by simp)
  refine ⟨P * D, F, mul_ne_zero hP0 hD, hFa, hFj, fun w hw => ?_⟩
  rw [Polynomial.map_mul, eval_mul, ← hDF w hw]
  have := hP w hw
  simp only
  field_simp

lemma neg (hI : PeriodRep w₀ I) : PeriodRep w₀ (fun w => -I w) := by
  have := hI.const_mul (c := -1) (neg_mem (one_mem _))
  simpa using this

lemma sub (hI : PeriodRep w₀ I) (hJ : PeriodRep w₀ J) : PeriodRep w₀ (fun w => I w - J w) := by
  simpa [sub_eq_add_neg] using hI.add hJ.neg

lemma mul_X (hI : PeriodRep w₀ I) : PeriodRep w₀ (fun w => (w : ℂ) * I w) := by
  simpa using hI.mul_ratpoly X

lemma mono {w₁ : ℝ} (hI : PeriodRep w₀ I) (h : w₀ ≤ w₁) : PeriodRep w₁ I := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  exact ⟨D, F, hD, hFa, hFj, fun w hw => hDF w (h.trans hw)⟩

end PeriodRep

end SemialgMoments.K.ThmZ
