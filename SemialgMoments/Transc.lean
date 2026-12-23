module

public import SemialgMoments.Bridge
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Transcendental coefficients (paper, Proposition `prop:transc`)

Continuous semialgebraic `φ, ψ` on `[0,1]³` such that `f = φ - (96/π) ψ` is non-zero almost
everywhere and all moments `∫ f^m`, `m ≥ 1`, vanish.
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments
namespace Transc

/-- `w = (u + i v) max(1 - u² - v², 0)`. -/
def w (u v : ℝ) : ℂ := (u + v * Complex.I) * (max (1 - (u ^ 2 + v ^ 2)) 0 : ℝ)

/-- The solution `u ∈ [-1,1]` of `y = (u+1)/2 + (u²-1)/8`. -/
def uu (y : ℝ) : ℝ := √(8 * y + 1) - 2

theorem continuous_w : Continuous fun q : ℝ × ℝ => w q.1 q.2 := by unfold w; fun_prop

theorem continuous_uu : Continuous uu := by unfold uu; fun_prop

/-! ## Angular integrals -/

theorem integral_exp_int {n : ℤ} (hn : n ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (n * Complex.I * θ) = 0 := by
  have hc : (n * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have : Complex.exp (n * Complex.I * (Real.pi : ℝ)) =
      Complex.exp (n * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩
  rw [this, sub_self, zero_div]

theorem angular {j : ℕ} (hj : 1 ≤ j) (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, ((r * Real.cos θ + 2) / 8 : ℂ) *
      Complex.exp (θ * Complex.I) ^ j = if j = 1 then (r * Real.pi / 8 : ℂ) else 0 := by
  have hint : ∀ (c : ℂ) (n : ℤ), IntervalIntegrable
      (fun θ : ℝ => c * Complex.exp (n * Complex.I * θ)) volume (-Real.pi) Real.pi := fun c n =>
    (by fun_prop : Continuous fun θ : ℝ => c * Complex.exp (n * Complex.I * θ)).intervalIntegrable _ _
  have h1 : ∀ θ : ℝ, ((r * Real.cos θ + 2) / 8 : ℂ) * Complex.exp (θ * Complex.I) ^ j =
      (r / 16 : ℂ) * Complex.exp ((j + 1 : ℤ) * Complex.I * θ) +
      (r / 16 : ℂ) * Complex.exp ((j - 1 : ℤ) * Complex.I * θ) +
      (1 / 4 : ℂ) * Complex.exp ((j : ℤ) * Complex.I * θ) := by
    intro θ
    have e1 : Complex.exp ((j + 1 : ℤ) * Complex.I * θ) =
        Complex.exp (θ * Complex.I) ^ j * Complex.exp (θ * Complex.I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp ((j - 1 : ℤ) * Complex.I * θ) =
        Complex.exp (θ * Complex.I) ^ j * Complex.exp (-θ * Complex.I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have e3 : Complex.exp ((j : ℤ) * Complex.I * θ) = Complex.exp (θ * Complex.I) ^ j := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, e2, e3, Complex.ofReal_cos, Complex.cos]; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_add ((hint _ _).add (hint _ _)) (hint _ _),
    intervalIntegral.integral_add (hint _ _) (hint _ _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_exp_int (n := j + 1) (by omega), integral_exp_int (n := j) (by omega)]
  split_ifs with h
  · subst h
    simp
    ring
  · rw [integral_exp_int (n := j - 1) (by omega)]; simp

/-! ## The moments of `w` -/

theorem w_zero {u v : ℝ} (h : 1 ≤ u ^ 2 + v ^ 2) : w u v = 0 := by
  unfold w; rw [max_eq_right (by linarith)]; simp

theorem plane_moment {j : ℕ} (hj : 1 ≤ j) :
    ∫ q : ℝ × ℝ, ((q.1 + 2) / 8 : ℂ) * w q.1 q.2 ^ j = if j = 1 then (Real.pi / 96 : ℂ) else 0 := by
  rw [← integral_comp_polarCoord_symm]
  have hw : ∀ p : ℝ × ℝ, w (p.1 * Real.cos p.2) (p.1 * Real.sin p.2) =
      p.1 * (max (1 - p.1 ^ 2) 0 : ℝ) * Complex.exp (p.2 * Complex.I) := by
    intro p
    have : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
    unfold w
    rw [this, Complex.exp_mul_I]; push_cast; ring
  let G : ℝ × ℝ → ℂ := fun p => (p.1 * (p.1 * (max (1 - p.1 ^ 2) 0 : ℝ)) ^ j : ℂ) *
    (((p.1 * Real.cos p.2 + 2) / 8 : ℂ) * Complex.exp (p.2 * Complex.I) ^ j)
  have hG : ∀ p : ℝ × ℝ, p.1 • (((polarCoord.symm p).1 + 2) / 8 *
      w (polarCoord.symm p).1 (polarCoord.symm p).2 ^ j : ℂ) = G p := by
    intro p
    simp only [polarCoord_symm_apply, G, hw, Complex.real_smul]
    push_cast; ring
  simp_rw [hG]
  have hGc : Continuous G := by simp only [G]; fun_prop
  have hsub : Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rintro ⟨a, b⟩ ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
  have hr : ∫ p in polarCoord.target, G p = ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, G p := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet hsub ?_
    rintro ⟨a, b⟩ ⟨h1, h2⟩
    have h1 : 0 < a ∧ b ∈ Ioo (-Real.pi) Real.pi := h1
    have ha : 1 < a := by
      by_contra h; exact h2 ⟨⟨h1.1, not_lt.1 h⟩, h1.2⟩
    have : max (1 - a ^ 2) 0 = 0 := max_eq_right (by nlinarith)
    have hj0 : j ≠ 0 := by omega
    simp [G, this, hj0]
  rw [hr, Measure.volume_eq_prod, setIntegral_prod _ (by
    refine (hGc.continuousOn.integrableOn_compact ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -Real.pi) (b := Real.pi)))).mono_set ?_
    exact prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)]
  have hin : ∀ r : ℝ, ∫ θ in Ioo (-Real.pi) Real.pi, G (r, θ) =
      (r * (r * (max (1 - r ^ 2) 0 : ℝ)) ^ j : ℂ) * if j = 1 then (r * Real.pi / 8 : ℂ) else 0 := by
    intro r
    rw [← angular hj r, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  simp_rw [hin]
  split_ifs with h
  · subst h
    have : ∀ r ∈ Ioc (0 : ℝ) 1, (r * (r * (max (1 - r ^ 2) 0 : ℝ)) ^ 1 : ℂ) * (r * Real.pi / 8) =
        ((Real.pi / 8 * (r ^ 3 - r ^ 5) : ℝ) : ℂ) := by
      intro r hr
      rw [max_eq_left (by nlinarith [hr.1, hr.2])]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioc this, integral_complex_ofReal,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by simp) (by simp), integral_pow, integral_pow]
    push_cast; ring
  · simp

/-- The unit square. -/
abbrev sq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- `w` in the coordinates of the unit square. -/
def W (q : ℝ × ℝ) : ℂ := w (uu q.1) (2 * q.2 - 1)

theorem continuous_W : Continuous W :=
  continuous_w.comp ((continuous_uu.comp continuous_fst).prodMk (by fun_prop))

theorem square_moment {j : ℕ} (hj : 1 ≤ j) :
    ∫ q in sq, W q ^ j = if j = 1 then (Real.pi / 96 : ℂ) else 0 := by
  rw [← plane_moment hj]
  have hint : ∀ F : ℝ × ℝ → ℂ, Continuous F → ∀ a b : ℝ, IntegrableOn F (Icc a b ×ˢ Icc a b) :=
    fun F hF a b => hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hW := continuous_W
  have hw := continuous_w
  -- right side: an iterated integral over `[-1,1]²`
  have hR : ∫ q : ℝ × ℝ, ((q.1 + 2) / 8 : ℂ) * w q.1 q.2 ^ j =
      ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, ((u + 2) / 8 : ℂ) * w u v ^ j := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), Measure.volume_eq_prod,
      setIntegral_prod _ (hint _ (by fun_prop) _ _),
      intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
    · refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      simp only
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
    · rintro ⟨u, v⟩ h
      rw [w_zero, zero_pow (by omega), mul_zero]
      by_contra hcon
      push Not at hcon
      exact h ⟨⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩,
        ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩⟩
  let K : ℝ → ℂ := fun u => ∫ v in (-1 : ℝ)..1, (1 / 2 : ℂ) * w u v ^ j
  have hK : Continuous K := by
    simp only [K]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
      have : Continuous fun q : ℝ × ℝ => (1 / 2 : ℂ) * w q.1 q.2 ^ j := by fun_prop
      exact this) _ _
  have hL : ∫ q in sq, W q ^ j = ∫ y in (0 : ℝ)..1, K (uu y) := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (hint _ (by fun_prop) _ _),
      intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    simp only [K, W]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_sub (fun v => w (uu y) v ^ j) two_ne_zero 1,
      intervalIntegral.integral_const_mul, Complex.real_smul]
    norm_num
  have hder : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (u ^ 2 + 4 * u + 3) / 8) ((u + 2) / 4) u := by
    intro u
    have := (((hasDerivAt_pow 2 u).add ((hasDerivAt_id u).const_mul 4)).add_const 3).div_const 8
    refine (this.congr_deriv ?_)
    simp; ring
  have hcv := intervalIntegral.integral_deriv_smul_comp (a := -1) (b := 1)
    (f := fun u : ℝ => (u ^ 2 + 4 * u + 3) / 8) (f' := fun u => (u + 2) / 4)
    (g := fun y => K (uu y)) (fun u _ => hder u) (by fun_prop) (hK.comp continuous_uu)
  norm_num at hcv
  rw [hL, hR, ← hcv]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (by norm_num)] at hu
  have huu : uu ((u ^ 2 + 4 * u + 3) / 8) = u := by
    unfold uu
    have : 8 * ((u ^ 2 + 4 * u + 3) / 8) + 1 = (u + 2) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by linarith [hu.1])]; ring
  simp only [huu, K]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  ring

/-! ## Coordinates on the cube -/

/-- `x ↦ ((x₁, x₂), x₀)`. -/
def T : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)).trans MeasurableEquiv.prodComm

theorem T_apply (x : Fin 3 → ℝ) : T x = ((x 1, x 2), x 0) := rfl

theorem measurePreserving_T : MeasurePreserving T := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact (Measure.measurePreserving_swap).comp (h2.comp h1)

theorem T_preimage : T ⁻¹' (sq ×ˢ Icc 0 1) = Icc (0 : Fin 3 → ℝ) 1 := by
  ext x
  simp only [mem_preimage, T_apply, mem_prod, mem_Icc, Pi.le_def, Fin.forall_fin_succ]
  simp
  tauto

/-- `φ = x`. -/
def φ (x : Fin 3 → ℝ) : ℂ := (x 0 : ℂ)

/-- `ψ = (1 - x) w`. -/
def ψ (x : Fin 3 → ℝ) : ℂ := (1 - x 0 : ℂ) * W (x 1, x 2)

theorem beta_one {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in Icc (0 : ℝ) 1, ((1 - x : ℂ) ^ 1 * (x : ℂ) ^ (m - 1)) = 1 / (m * (m + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have : ∀ x : ℝ, (1 - x : ℂ) ^ 1 * (x : ℂ) ^ (n + 1 - 1) = ((x ^ n - x ^ (n + 1) : ℝ) : ℂ) := by
    intro x; simp only [Nat.add_sub_cancel]; push_cast; ring
  simp_rw [this]
  rw [integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (by simp) (by simp), integral_pow, integral_pow]
  have h1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n + 1 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  push_cast
  simp
  field_simp
  ring

theorem moment_eq (t : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in Icc (0 : Fin 3 → ℝ) 1, (φ x + t * ψ x) ^ m = (1 + t * Real.pi / 96) / (m + 1) := by
  have hW := continuous_W
  let F : (ℝ × ℝ) × ℝ → ℂ := fun p => (p.2 + t * ((1 - p.2) * W p.1)) ^ m
  have h1 := measurePreserving_T.setIntegral_preimage_emb T.measurableEmbedding F (sq ×ˢ Icc 0 1)
  rw [T_preimage] at h1
  have h2 : ∀ x, F (T x) = (φ x + t * ψ x) ^ m := fun x => rfl
  simp_rw [h2] at h1
  rw [h1]
  have h3 : ∀ p, F p = ∑ k ∈ Finset.range (m + 1),
      (m.choose k * t ^ k * W p.1 ^ k) * ((1 - p.2 : ℂ) ^ k * (p.2 : ℂ) ^ (m - k)) := by
    intro p
    simp only [F]
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_pow]; ring
  simp_rw [h3]
  rw [integral_finsetSum _ fun k _ => by
    refine Continuous.continuousOn (by fun_prop) |>.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)]
  have h4 : ∀ k, ∫ p in sq ×ˢ Icc (0 : ℝ) 1, (m.choose k * t ^ k * W p.1 ^ k) *
      ((1 - p.2 : ℂ) ^ k * (p.2 : ℂ) ^ (m - k)) =
      (m.choose k * t ^ k * ∫ q in sq, W q ^ k) *
        ∫ x in Icc (0 : ℝ) 1, (1 - x : ℂ) ^ k * (x : ℂ) ^ (m - k) := by
    intro k
    rw [← integral_const_mul (_ : ℂ) (fun q => W q ^ k), Measure.volume_eq_prod]
    exact setIntegral_prod_mul (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))
      (fun q => (m.choose k * t ^ k * W q ^ k : ℂ)) (fun x : ℝ => (1 - x : ℂ) ^ k * (x : ℂ) ^ (m - k)) _ _
  simp_rw [h4]
  rw [← Finset.sum_erase_add _ _ (show 0 ∈ Finset.range (m + 1) by simp)]
  rw [Finset.sum_eq_single 1]
  · rw [square_moment le_rfl, beta_one hm]
    have e0 : ∫ q in sq, W q ^ 0 = 1 := by
      simp only [pow_zero]
      rw [setIntegral_const, Measure.real, Measure.volume_eq_prod, Measure.prod_prod]; simp
    have e1 : ∫ x in Icc (0 : ℝ) 1, (1 - x : ℂ) ^ 0 * (x : ℂ) ^ (m - 0) = 1 / (m + 1) := by
      have : ∀ x : ℝ, (1 - x : ℂ) ^ 0 * (x : ℂ) ^ (m - 0) = ((x ^ m : ℝ) : ℂ) := by
        intro x; simp
      simp_rw [this]
      rw [integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      simp
    rw [e0, e1]
    have h5 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have h6 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simp
    field_simp
    ring
  · intro k hk hk1
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    rw [square_moment (by omega), ite_eq_right hk1]; simp
  · intro h; exact absurd (by simp; omega) h

/-- `x + t (1 - x) w` is non-zero almost everywhere. -/
theorem ae_ne_zero (t : ℂ) : ∀ᵐ x : Fin 3 → ℝ, φ x + t * ψ x ≠ 0 := by
  have hW := continuous_W
  let F : (ℝ × ℝ) × ℝ → ℂ := fun p => p.2 + t * ((1 - p.2) * W p.1)
  have hF : Continuous F := by simp only [F]; fun_prop
  have hm : MeasurableSet {p | F p = 0} := hF.measurable (measurableSet_singleton 0)
  have h0 : volume {p | F p = 0} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine ae_of_all _ fun y => ?_
    refine Set.Subsingleton.measure_zero (fun a ha b hb => ?_) _
    have ha : (a + t * ((1 - a) * W y) : ℂ) = 0 := ha
    have hb : (b + t * ((1 - b) * W y) : ℂ) = 0 := hb
    by_contra hab
    have h1 : (a - b : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
    have h2 : (1 - t * W y) = 0 := by
      apply mul_left_cancel₀ h1; linear_combination ha - hb
    have : (1 : ℂ) = 0 := by linear_combination ha + (1 - a) * h2
    exact one_ne_zero this
  have h1 := measurePreserving_T.measure_preimage hm.nullMeasurableSet
  rw [h0] at h1
  rw [ae_iff]
  simp only [not_not]
  exact h1

end Transc

open Transc in
/-- **Proposition (transcendental coefficients).** There are continuous semialgebraic `φ, ψ` such
that `f = φ - (96/π) ψ` is non-zero almost everywhere on the cube `[0,1]³` and has vanishing moments
`∫ f^m = 0` for all `m ≥ 1`. -/
theorem proposition_transc : ∃ φ ψ : (Fin 3 → ℝ) → ℂ, SemialgFun φ ∧ SemialgFun ψ ∧
    Continuous φ ∧ Continuous ψ ∧
    (∀ᵐ x ∂(volume.restrict (Icc (0 : Fin 3 → ℝ) 1)), φ x - (96 / Real.pi : ℂ) * ψ x ≠ 0) ∧
    ∀ m : ℕ, 1 ≤ m → ∫ x in Icc (0 : Fin 3 → ℝ) 1, (φ x - (96 / Real.pi : ℂ) * ψ x) ^ m = 0 := by
  have hW := continuous_W
  have hs : ∀ x, φ x - (96 / Real.pi : ℂ) * ψ x = φ x + (-(96 / Real.pi) : ℂ) * ψ x := fun x => by
    ring
  refine ⟨φ, ψ, semialgFun_iff.2 ?_, semialgFun_iff.2 ?_, by unfold φ; fun_prop,
    by unfold ψ; fun_prop, ?_, fun m hm => ?_⟩
  · unfold φ; sadef
  · unfold ψ W w uu; sadef
  · simp_rw [hs]; exact ae_restrict_of_ae (ae_ne_zero _)
  · simp_rw [hs]
    rw [moment_eq _ hm]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (1 + -(96 / Real.pi : ℂ) * Real.pi / 96) = 0 := by field_simp; ring
    rw [this, zero_div]

end SemialgMoments

end
