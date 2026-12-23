module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Real Beta integrals on `(0,1)`

`integral_rBeta`: `∫_0^1 x^{a-1} (1-x)^{b-1} dx = Γ(a)Γ(b)/Γ(a+b)` for `a, b > 0`, with
integrability, and the limit `w Γ(w) Γ(b)/Γ(w+b) → 1` as `w → 0+`.
-/

open MeasureTheory Set Filter Topology Real

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The real Beta integrand. -/
def rBeta (a b x : ℝ) : ℝ := x ^ (a - 1) * (1 - x) ^ (b - 1)

theorem rBeta_cast {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((rBeta a b x : ℝ) : ℂ) = (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) := by
  have h1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
  rw [rBeta, Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow h1]
  push_cast; ring_nf

theorem integrableOn_rBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (rBeta a b) (Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa using ha)
    (by simpa using hb)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  have h2 := (h.mono_set Ioo_subset_Ioc_self).re
  refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioo
  simp only
  rw [← rBeta_cast hx]; rfl

theorem integral_rBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioo (0 : ℝ) 1, rBeta a b x = Gamma a * Gamma b / Gamma (a + b) := by
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hB : Complex.betaIntegral a b = ((∫ x in Ioo (0 : ℝ) 1, rBeta a b x : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => (rBeta_cast hx).symm
  rw [hB, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at hG
  have hne : Gamma (a + b) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  rw [eq_div_iff hne]
  have : Gamma a * Gamma b = Gamma (a + b) * ∫ x in Ioo (0 : ℝ) 1, rBeta a b x := by
    exact_mod_cast hG
  rw [this]; ring

theorem tendsto_mul_Gamma_ratio {b : ℝ} (hb : 0 < b) :
    Tendsto (fun w : ℝ => w * (Gamma w * Gamma b / Gamma (w + b))) (𝓝[>] 0) (𝓝 1) := by
  have hc1 : ContinuousAt Gamma 1 :=
    (differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith).continuousAt
  have hcb : ContinuousAt Gamma b :=
    (differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith).continuousAt
  have l1 : Tendsto (fun w : ℝ => Gamma (w + 1)) (𝓝 0) (𝓝 (Gamma 1)) := by
    have h : Tendsto (fun w : ℝ => w + 1) (𝓝 0) (𝓝 1) := by
      simpa using (continuous_add_const (1 : ℝ)).tendsto 0
    exact hc1.tendsto.comp h
  have l2 : Tendsto (fun w : ℝ => Gamma (w + b)) (𝓝 0) (𝓝 (Gamma b)) := by
    have h : Tendsto (fun w : ℝ => w + b) (𝓝 0) (𝓝 b) := by
      simpa using (continuous_add_const b).tendsto 0
    exact hcb.tendsto.comp h
  have hGb : Gamma b ≠ 0 := (Gamma_pos_of_pos hb).ne'
  have l3 := (l1.mul_const (Gamma b)).div l2 hGb
  rw [Gamma_one, one_mul, div_self hGb] at l3
  refine (l3.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := (show (0 : ℝ) < w from hw).ne'
  simp only [Pi.div_apply]
  rw [Gamma_add_one hw0]; ring

end SemialgMoments

end
