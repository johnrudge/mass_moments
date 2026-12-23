module

public import Problem26.Claims
public import Problem26.Route
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Lemma A: the bulk estimate (paper, Lemmas 4.4–4.6; Mathlib only)

`Problem26.LemmaAProof.lemmaA : ∀ n, LemmaA n`, i.e. for every nonzero `f` and every sector
`S_0 = sector ρ θ₁ θ₂` (`ρ > 0`), `B(w) = ∫∫_{S_0} |s|^w (s/s̄²) Φ_real(s) dA` converges absolutely
and is bounded uniformly for `w ∈ (0,1]`. The statement is `Problem26.LemmaA` (`Problem26.Claims`).
The constants differ from those of the paper.

`Problem26.Route.R_KZ_of_thimbleMellin : ThimbleMellin n → R_KZ n` is a corollary which the main
proof does not use.

Proof.
1. *Log-integrability* (`lintegral_Lg_mv`; paper, Lemma 4.4): with `Lg z = (-log|z|)⁺` (`= ⊤` at
   `z = 0`), `∫_Q Lg(f) < ∞` for every nonzero `f ∈ ℂ[x_1..x_n]`. Induction on `n` via
   `finSuccEquiv` and Tonelli. Fibre estimate (`lintegral_Lg_poly`): factor `p = c ∏ (t - r_i)` over
   `ℂ`; `Lg(t - r) ≤ Lg(t - Re r)` and `∫_ℝ (-log|u|)⁺ du = 2`, so
   `∫_0^1 Lg(p(t)) dt ≤ Lg(c) + 2 deg p` *uniformly in the roots*; `c` is the leading coefficient, a
   nonzero polynomial in the remaining variables.
2. *2D potential estimate* (`K_bound`; compare the paper, Lemma 4.5):
   `∫_{|s|<ρ} dA/(|s||s−z|) ≤ 12π + 4π|log ρ| + 4π Lg(z)` (split at `|s| = 2|z|`; polar
   coordinates).
3. *Assembly* (`lemmaA`): `|s|^w ≤ max 1 ρ` on `|s| < ρ`, `|s/s̄²| = 1/|s|`,
   `|Φ_real(s)| ≤ ∫_Q |s − f|⁻¹`; Tonelli and 1–2 give a `w`-independent finite bound.
-/

open MeasureTheory MvPolynomial Filter Topology Set
open scoped ENNReal

@[expose] public section

namespace Problem26.LemmaAProof

/-- `Lg z = (-log ‖z‖)⁺` for `z ≠ 0`, and `⊤` at `z = 0`. -/
noncomputable def Lg (z : ℂ) : ℝ≥0∞ := if z = 0 then ⊤ else ENNReal.ofReal (-Real.log ‖z‖)

theorem Lg_zero : Lg 0 = ⊤ := by simp [Lg]

theorem Lg_of_ne {z : ℂ} (hz : z ≠ 0) : Lg z = ENNReal.ofReal (-Real.log ‖z‖) := by
  simp [Lg, hz]

theorem Lg_lt_top {z : ℂ} (hz : z ≠ 0) : Lg z < ⊤ := by
  rw [Lg_of_ne hz]; exact ENNReal.ofReal_lt_top

theorem measurable_Lg : Measurable Lg := by
  unfold Lg
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm).neg

theorem Lg_mul_le (a b : ℂ) : Lg (a * b) ≤ Lg a + Lg b := by
  by_cases ha : a = 0
  · simp [ha, Lg_zero]
  by_cases hb : b = 0
  · simp [hb, Lg_zero]
  rw [Lg_of_ne ha, Lg_of_ne hb, Lg_of_ne (mul_ne_zero ha hb), norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb), neg_add]
  exact ENNReal.ofReal_add_le

theorem Lg_anti {a b : ℂ} (h : ‖a‖ ≤ ‖b‖) : Lg b ≤ Lg a := by
  by_cases ha : a = 0
  · simp [ha, Lg_zero]
  have hb : b ≠ 0 := by
    intro hb; rw [hb, norm_zero] at h; exact ha (norm_le_zero_iff.1 h)
  rw [Lg_of_ne ha, Lg_of_ne hb]
  apply ENNReal.ofReal_le_ofReal
  have := Real.log_le_log (norm_pos_iff.2 ha) h
  linarith

theorem Lg_multiset_prod_le (m : Multiset ℂ) : Lg m.prod ≤ (m.map Lg).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [Lg_of_ne one_ne_zero]
  | cons a m ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (Lg_mul_le _ _).trans (add_le_add le_rfl ih)

theorem ae_ne_real (a : ℝ) : ∀ᵐ u : ℝ, u ≠ a :=
  compl_mem_ae_iff.2 (measure_singleton a)

/-- `∫_ℝ (-log|u|)⁺ du = 2`. -/
theorem lintegral_Lg_real : ∫⁻ u : ℝ, Lg (u : ℂ) ≤ 2 := by
  have h1 : ∀ᵐ u : ℝ, Lg (u : ℂ) = ENNReal.ofReal (-Real.log u) := by
    filter_upwards [ae_ne_real 0] with u hu
    rw [Lg_of_ne (by exact_mod_cast hu), Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  rw [lintegral_congr_ae h1]
  have hsupp : Function.support (fun u : ℝ => ENNReal.ofReal (-Real.log u)) ⊆ Ioo (-1) 1 := by
    intro u hu
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    rw [← Real.log_abs] at hu
    have : |u| < 1 := (Real.log_neg_iff (abs_pos.2 hu0)).1 (by linarith)
    exact abs_lt.1 this
  rw [← setLIntegral_eq_of_support_subset hsupp]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_neg, integral_log]
    norm_num
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
      intervalIntegral.intervalIntegrable_log'.neg
  · refine ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => ?_)
    simp only [Pi.zero_apply, Left.nonneg_neg_iff]
    rw [← Real.log_abs]
    exact Real.log_nonpos (abs_nonneg u) (abs_le.2 ⟨hu.1.le, hu.2.le⟩)

theorem lintegral_Lg_sub_le (r : ℂ) : ∫⁻ t in Icc (0:ℝ) 1, Lg ((t : ℂ) - r) ≤ 2 := by
  calc ∫⁻ t in Icc (0:ℝ) 1, Lg ((t : ℂ) - r)
      ≤ ∫⁻ t in Icc (0:ℝ) 1, Lg (((t - r.re : ℝ)) : ℂ) := by
        apply lintegral_mono; intro t
        apply Lg_anti
        rw [Complex.norm_real, Real.norm_eq_abs]
        have := Complex.abs_re_le_norm ((t:ℂ) - r)
        simpa using this
    _ ≤ ∫⁻ t, Lg (((t - r.re : ℝ)) : ℂ) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ u : ℝ, Lg (u : ℂ) := lintegral_sub_right_eq_self (fun u : ℝ => Lg (u : ℂ)) r.re
    _ ≤ 2 := lintegral_Lg_real

/-- One variable: `∫_0^1 (-log|p(t)|)⁺ dt ≤ (-log|lc p|)⁺ + 2 deg p`. -/
theorem lintegral_Lg_poly (p : Polynomial ℂ) :
    ∫⁻ t in Icc (0:ℝ) 1, Lg (p.eval (t : ℂ)) ≤ Lg p.leadingCoeff + 2 * p.natDegree := by
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have hpt : ∀ t : ℝ, Lg (p.eval (t:ℂ)) ≤
      Lg p.leadingCoeff + (p.roots.map fun r => Lg ((t:ℂ) - r)).sum := by
    intro t
    conv_lhs => rw [← hfac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    refine (Lg_mul_le _ _).trans (add_le_add le_rfl ?_)
    refine (Lg_multiset_prod_le _).trans (le_of_eq ?_)
    simp [Multiset.map_map]
  have key : ∀ m : Multiset ℂ, ∫⁻ t in Icc (0:ℝ) 1, (m.map fun r => Lg ((t:ℂ) - r)).sum
      ≤ 2 * (Multiset.card m : ℝ≥0∞) := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      have hm : Measurable fun t : ℝ => Lg ((t:ℂ) - a) :=
        measurable_Lg.comp (Complex.measurable_ofReal.sub_const a)
      rw [lintegral_add_left hm]
      calc _ ≤ 2 + 2 * (Multiset.card m : ℝ≥0∞) := add_le_add (lintegral_Lg_sub_le a) ih
        _ = _ := by push_cast; ring
  calc ∫⁻ t in Icc (0:ℝ) 1, Lg (p.eval (t : ℂ))
      ≤ ∫⁻ t in Icc (0:ℝ) 1, (Lg p.leadingCoeff + (p.roots.map fun r => Lg ((t:ℂ) - r)).sum) :=
        lintegral_mono hpt
    _ = Lg p.leadingCoeff * volume (Icc (0:ℝ) 1) +
          ∫⁻ t in Icc (0:ℝ) 1, (p.roots.map fun r => Lg ((t:ℂ) - r)).sum := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
    _ ≤ Lg p.leadingCoeff + 2 * p.natDegree := by
        rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
        refine add_le_add le_rfl ((key _).trans ?_)
        gcongr
        exact_mod_cast Polynomial.card_roots' p

/-- The product probability measure on the cube. -/
noncomputable def cubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => volume.restrict (Icc (0:ℝ) 1)

instance (n : ℕ) : IsFiniteMeasure (cubeMeasure n) := ⟨by
  rw [cubeMeasure, Measure.pi_univ]
  simp [Real.volume_Icc]⟩

theorem volume_restrict_cube (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (Icc 0 1) = cubeMeasure n := by
  rw [cubeMeasure, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rfl

theorem measurable_eval_real {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    Measurable fun x : Fin n → ℝ => eval (fun i => (x i : ℂ)) f :=
  ((MvPolynomial.continuous_eval f).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))).measurable

/-- **Log-integrability**: `∫_Q (-log|f|)⁺ < ∞` (and `f ≠ 0` a.e.) for a nonzero polynomial. -/
theorem lintegral_Lg_mv : ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℂ), f ≠ 0 →
    ∫⁻ x, Lg (eval (fun i => (x i : ℂ)) f) ∂(cubeMeasure n) < ⊤
  | 0, f, hf => by
    obtain ⟨c, rfl⟩ : ∃ c, f = C c := ⟨_, eq_C_of_isEmpty f⟩
    have hc : c ≠ 0 := by rintro rfl; simp at hf
    simp only [eval_C, lintegral_const]
    exact ENNReal.mul_lt_top (Lg_lt_top hc) (measure_lt_top _ _)
  | n + 1, f, hf => by
    set F := finSuccEquiv ℂ n f with hFdef
    have hF : F ≠ 0 := by
      intro h; apply hf
      have := congrArg (finSuccEquiv ℂ n).symm h
      simpa [F] using this
    have hlc : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hF
    have ih := lintegral_Lg_mv n _ hlc
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => volume.restrict (Icc (0:ℝ) 1)) 0
    set G : (Fin (n+1) → ℝ) → ℝ≥0∞ := fun x => Lg (eval (fun i => (x i : ℂ)) f)
    have hGm : Measurable G := measurable_Lg.comp (measurable_eval_real f)
    have h1 : ∫⁻ x, G x ∂(cubeMeasure (n+1)) =
        ∫⁻ y, G (e.symm y) ∂((volume.restrict (Icc (0:ℝ) 1)).prod (cubeMeasure n)) :=
      ((MeasurePreserving.symm _ hmp).lintegral_comp_emb e.symm.measurableEmbedding G).symm
    have hcons : ∀ (t : ℝ) (x' : Fin n → ℝ),
        G (e.symm (t, x')) = Lg (eval (Fin.cons (t : ℂ) (fun j => (x' j : ℂ))) f) := by
      intro t x'
      have hes : e.symm (t, x') = (Fin.cons t x' : Fin (n+1) → ℝ) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;>
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.insertNth_zero']
      have hfun : (fun i => (((Fin.cons t x' : Fin (n+1) → ℝ) i : ℝ) : ℂ)) =
          Fin.cons (t : ℂ) (fun j => (x' j : ℂ)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      simp only [G, hes, hfun]
    have fiber : ∀ x' : Fin n → ℝ,
        ∫⁻ t in Icc (0:ℝ) 1, G (e.symm (t, x')) ≤
          Lg (eval (fun j => (x' j : ℂ)) F.leadingCoeff) + 2 * F.natDegree := by
      intro x'
      simp_rw [hcons]
      by_cases h0 : eval (fun j => (x' j : ℂ)) F.leadingCoeff = 0
      · rw [h0, Lg_zero, top_add]; exact le_top
      simp_rw [eval_eq_eval_mv_eval']
      refine (lintegral_Lg_poly _).trans (le_of_eq ?_)
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ h0,
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ h0]
    rw [show (∫⁻ x, Lg (eval (fun i => (x i : ℂ)) f) ∂(cubeMeasure (n+1))) =
        ∫⁻ x, G x ∂(cubeMeasure (n+1)) from rfl, h1,
      lintegral_prod_symm (fun y => G (e.symm y)) (hGm.comp e.symm.measurable).aemeasurable]
    calc ∫⁻ x', ∫⁻ t, G (e.symm (t, x')) ∂(volume.restrict (Icc (0:ℝ) 1)) ∂(cubeMeasure n)
        ≤ ∫⁻ x', (Lg (eval (fun j => (x' j : ℂ)) F.leadingCoeff) + 2 * F.natDegree)
            ∂(cubeMeasure n) := lintegral_mono fiber
      _ = ∫⁻ x', Lg (eval (fun j => (x' j : ℂ)) F.leadingCoeff) ∂(cubeMeasure n) +
            2 * F.natDegree * cubeMeasure n univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨ih, ENNReal.mul_lt_top ?_ (measure_lt_top _ _)⟩
          exact ENNReal.mul_lt_top (by simp) (by simp)



open Real in
/-- Radial integration in `ℂ` (polar coordinates). -/
theorem lintegral_radial (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ s : ℂ, G ‖s‖ =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * G r := by
  rw [← Complex.lintegral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  simp_rw [Complex.norm_polarCoord_symm, smul_eq_mul]
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * G |p.1| :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hG.comp (continuous_abs.measurable.comp measurable_fst))
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ (by simp), mul_comm]
  congr 1
  · ring_nf
  · refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [abs_of_pos (show (0:ℝ) < r from hr)]

theorem ae_ne_complex (a : ℂ) : ∀ᵐ s : ℂ, s ≠ a :=
  compl_mem_ae_iff.2 (measure_singleton a)

theorem measurable_G1 (R : ℝ) :
    Measurable ((Iio R).indicator (fun r : ℝ => ENNReal.ofReal r⁻¹)) :=
  (ENNReal.measurable_ofReal.comp measurable_inv).indicator measurableSet_Iio

theorem measurable_G3 (a b : ℝ) :
    Measurable ((Ico a b).indicator (fun r : ℝ => ENNReal.ofReal (2 / r ^ 2))) :=
  (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.pow_const 2))).indicator
    measurableSet_Ico

open Real in
theorem lintegral_G1 (R : ℝ) :
    ∫⁻ s : ℂ, (Iio R).indicator (fun r : ℝ => ENNReal.ofReal r⁻¹) ‖s‖ =
      ENNReal.ofReal (2 * π) * ENNReal.ofReal R := by
  rw [lintegral_radial _ (measurable_G1 R)]
  congr 1
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (g := (Iio R).indicator (1 : ℝ → ℝ≥0∞)) (fun r hr => ?_)]
  · rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  · have hr : (0:ℝ) < r := hr
    by_cases h : r < R
    · rw [indicator_of_mem (show r ∈ Iio R from h), indicator_of_mem (show r ∈ Iio R from h),
        ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne']
      simp
    · rw [indicator_of_notMem (show r ∉ Iio R from h), indicator_of_notMem (show r ∉ Iio R from h),
        mul_zero]

theorem lintegral_G3_le (a b : ℝ) (ha : 0 < a) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r *
        (Ico a b).indicator (fun r : ℝ => ENNReal.ofReal (2 / r ^ 2)) r ≤
      ENNReal.ofReal (2 * (Real.log b - Real.log a)) := by
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (g := (Ico a b).indicator (fun r : ℝ => ENNReal.ofReal (2 / r))) (fun r hr => ?_)]
  · refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator measurableSet_Ico]
    rcases le_or_gt b a with hba | hab
    · rw [Ico_eq_empty (not_lt.2 hba), Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal]
    · apply le_of_eq
      congr 1
      rw [← intervalIntegral.integral_of_le hab.le]
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans hab),
        Real.log_div (ha.trans hab).ne' ha.ne']
    · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      exact continuousOn_const.div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne')
    · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => ?_)
      have : 0 < r := ha.trans hr.1
      simp only [Pi.zero_apply]; positivity
  · have hr : (0:ℝ) < r := hr
    by_cases h : r ∈ Ico a b
    · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul hr.le]
      congr 1
      field_simp
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

open Real in
/-- **The 2D potential estimate**: `∫_{|s|<ρ} dA/(|s||s−z|) ≤ 12π + 4π|log ρ| + 4π (-log|z|)⁺`. -/
theorem K_bound (ρ : ℝ) (z : ℂ) :
    ∫⁻ s in Metric.ball (0:ℂ) ρ, ‖s‖ₑ⁻¹ * ‖s - z‖ₑ⁻¹ ≤
      ENNReal.ofReal (12 * π) + ENNReal.ofReal (4 * π) * ENNReal.ofReal |Real.log ρ| +
        ENNReal.ofReal (4 * π) * Lg z := by
  have h4pi : ENNReal.ofReal (4 * π) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  by_cases hz : z = 0
  · rw [hz, Lg_zero, ENNReal.mul_top h4pi, add_top]; exact le_top
  set r0 := ‖z‖ with hr0def
  have hr0 : 0 < r0 := norm_pos_iff.2 hz
  set G1 := (Iio (3 * r0)).indicator (fun r : ℝ => ENNReal.ofReal r⁻¹)
  set G3 := (Ico (2 * r0) ρ).indicator (fun r : ℝ => ENNReal.ofReal (2 / r ^ 2))
  have hpt : ∀ s : ℂ, s ≠ 0 → s ≠ z → ‖s‖ < ρ → ‖s‖ₑ⁻¹ * ‖s - z‖ₑ⁻¹ ≤
      ENNReal.ofReal r0⁻¹ * G1 ‖s‖ + ENNReal.ofReal r0⁻¹ * G1 ‖s - z‖ + G3 ‖s‖ := by
    intro s hs0 hsz hsρ
    have ha : 0 < ‖s‖ := norm_pos_iff.2 hs0
    have hb : 0 < ‖s - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hsz)
    have htri : r0 ≤ ‖s‖ + ‖s - z‖ := by simpa using norm_sub_le s (s - z)
    have htri2 : ‖s‖ ≤ ‖s - z‖ + r0 := by simpa using norm_add_le (s - z) z
    have htri3 : ‖s - z‖ ≤ ‖s‖ + r0 := norm_sub_le s z
    have hL : ‖s‖ₑ⁻¹ * ‖s - z‖ₑ⁻¹ = ENNReal.ofReal (‖s‖⁻¹ * ‖s - z‖⁻¹) := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos ha,
        ← ENNReal.ofReal_inv_of_pos hb, ENNReal.ofReal_mul (by positivity)]
    rw [hL]
    by_cases h2 : ‖s‖ < 2 * r0
    · have h1 : ‖s‖ ∈ Iio (3 * r0) := by simp only [mem_Iio]; linarith
      have h1' : ‖s - z‖ ∈ Iio (3 * r0) := by simp only [mem_Iio]; linarith
      simp only [G1]
      rw [indicator_of_mem h1, indicator_of_mem h1']
      refine le_trans ?_ (le_add_right le_rfl)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show r0⁻¹ * ‖s‖⁻¹ + r0⁻¹ * ‖s - z‖⁻¹ = (‖s‖ + ‖s - z‖) / (r0 * ‖s‖ * ‖s - z‖) by
        field_simp; ring]
      rw [le_div_iff₀ (by positivity)]
      calc ‖s‖⁻¹ * ‖s - z‖⁻¹ * (r0 * ‖s‖ * ‖s - z‖) = r0 := by field_simp
        _ ≤ _ := htri
    · push Not at h2
      have h3 : ‖s‖ ∈ Ico (2 * r0) ρ := ⟨h2, hsρ⟩
      simp only [G3]
      rw [indicator_of_mem h3]
      refine le_trans ?_ (le_add_left le_rfl)
      apply ENNReal.ofReal_le_ofReal
      have hb2 : ‖s‖ ≤ 2 * ‖s - z‖ := by linarith
      rw [show ‖s‖⁻¹ * ‖s - z‖⁻¹ = 1 / (‖s‖ * ‖s - z‖) by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hm1 : Measurable fun s : ℂ => G1 ‖s‖ := (measurable_G1 _).comp measurable_norm
  have hm1' : Measurable fun s : ℂ => G1 ‖s - z‖ :=
    (measurable_G1 _).comp (measurable_norm.comp (measurable_id.sub_const z))
  have hm3 : Measurable fun s : ℂ => G3 ‖s‖ := (measurable_G3 _ _).comp measurable_norm
  have hI1 : ∫⁻ s : ℂ, G1 ‖s‖ = ENNReal.ofReal (2 * π) * ENNReal.ofReal (3 * r0) :=
    lintegral_G1 _
  have hI1' : ∫⁻ s : ℂ, G1 ‖s - z‖ = ENNReal.ofReal (2 * π) * ENNReal.ofReal (3 * r0) := by
    rw [lintegral_sub_right_eq_self (fun s : ℂ => G1 ‖s‖) z, hI1]
  have hI3 : ∫⁻ s : ℂ, G3 ‖s‖ ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (2 * (Real.log ρ - Real.log (2 * r0))) := by
    rw [lintegral_radial _ (measurable_G3 _ _)]
    exact mul_le_mul' le_rfl (lintegral_G3_le _ _ (by positivity))
  have hc1 : ENNReal.ofReal r0⁻¹ * (ENNReal.ofReal (2 * π) * ENNReal.ofReal (3 * r0)) =
      ENNReal.ofReal (6 * π) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  have hc3 : ENNReal.ofReal (2 * π) * ENNReal.ofReal (2 * (Real.log ρ - Real.log (2 * r0))) ≤
      ENNReal.ofReal (4 * π) * ENNReal.ofReal |Real.log ρ| + ENNReal.ofReal (4 * π) * Lg z := by
    rw [Lg_of_ne hz, ← mul_add, ← ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul' le_rfl ENNReal.ofReal_add_le)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.log_mul (by norm_num) hr0.ne']
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hla : Real.log ρ ≤ |Real.log ρ| := le_abs_self _
    have hpi := Real.pi_pos
    nlinarith
  calc ∫⁻ s in Metric.ball (0:ℂ) ρ, ‖s‖ₑ⁻¹ * ‖s - z‖ₑ⁻¹
      ≤ ∫⁻ s in Metric.ball (0:ℂ) ρ,
          (ENNReal.ofReal r0⁻¹ * G1 ‖s‖ + ENNReal.ofReal r0⁻¹ * G1 ‖s - z‖ + G3 ‖s‖) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (ae_ne_complex 0),
          ae_restrict_of_ae (ae_ne_complex z)] with s hs h0 hz'
        exact hpt s h0 hz' (by simpa using hs)
    _ ≤ ∫⁻ s, (ENNReal.ofReal r0⁻¹ * G1 ‖s‖ + ENNReal.ofReal r0⁻¹ * G1 ‖s - z‖ + G3 ‖s‖) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal r0⁻¹ * (∫⁻ s : ℂ, G1 ‖s‖) + ENNReal.ofReal r0⁻¹ * (∫⁻ s : ℂ, G1 ‖s - z‖) +
          ∫⁻ s : ℂ, G3 ‖s‖ := by
        have hs12 : Measurable fun s : ℂ =>
            ENNReal.ofReal r0⁻¹ * G1 ‖s‖ + ENNReal.ofReal r0⁻¹ * G1 ‖s - z‖ :=
          (hm1.const_mul _).add (hm1'.const_mul _)
        have hs1 : Measurable fun s : ℂ => ENNReal.ofReal r0⁻¹ * G1 ‖s‖ := hm1.const_mul _
        rw [lintegral_add_left hs12, lintegral_add_left hs1, lintegral_const_mul _ hm1,
          lintegral_const_mul _ hm1']
    _ ≤ ENNReal.ofReal (6 * π) + ENNReal.ofReal (6 * π) +
          (ENNReal.ofReal (4 * π) * ENNReal.ofReal |Real.log ρ| +
            ENNReal.ofReal (4 * π) * Lg z) := by
        rw [hI1, hI1', hc1]
        exact add_le_add le_rfl (hI3.trans hc3)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
        congr 3; ring

/-! ## Assembly -/

theorem measurableSet_sector (ρ θ₁ θ₂ : ℝ) : MeasurableSet (sector ρ θ₁ θ₂) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    ((measurableSet_lt measurable_norm measurable_const).inter
      ((measurableSet_lt measurable_const Complex.measurable_arg).inter
        (measurableSet_lt Complex.measurable_arg measurable_const)))

theorem stronglyMeasurable_PhiReal {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    StronglyMeasurable (PhiReal f) := by
  unfold PhiReal
  refine StronglyMeasurable.integral_prod_right ?_
  refine Measurable.stronglyMeasurable ?_
  exact (measurable_fst.sub ((measurable_eval_real f).comp measurable_snd)).inv

theorem measurable_mellinIntegrand {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : ℝ) :
    Measurable (mellinIntegrand f w) := by
  unfold mellinIntegrand
  refine Measurable.mul (Measurable.mul ?_ ?_) (stronglyMeasurable_PhiReal f).measurable
  · exact Complex.measurable_ofReal.comp (measurable_norm.pow_const w)
  · exact measurable_id.div (Complex.continuous_conj.measurable.pow_const 2)

theorem norm_coef_le {w : ℝ} (hw : w ∈ Ioc (0:ℝ) 1) {ρ : ℝ} {s : ℂ} (hs0 : s ≠ 0)
    (hsρ : ‖s‖ < ρ) :
    ‖((‖s‖ ^ w : ℝ) : ℂ) * (s / (starRingEnd ℂ s) ^ 2)‖ₑ ≤
      ENNReal.ofReal (max 1 ρ) * ‖s‖ₑ⁻¹ := by
  have ha : 0 < ‖s‖ := norm_pos_iff.2 hs0
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos ha,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul, norm_div, norm_pow, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hpow : ‖s‖ ^ w ≤ max 1 ρ := by
    rcases le_or_gt ‖s‖ 1 with h | h
    · exact (Real.rpow_le_one ha.le h hw.1.le).trans (le_max_left _ _)
    · calc ‖s‖ ^ w ≤ ‖s‖ ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hw.2
        _ = ‖s‖ := Real.rpow_one _
        _ ≤ max 1 ρ := hsρ.le.trans (le_max_right _ _)
  rw [show ‖s‖ ^ w * (‖s‖ / ‖s‖ ^ 2) = ‖s‖ ^ w * ‖s‖⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

theorem enorm_PhiReal_le {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (s : ℂ) :
    ‖PhiReal f s‖ₑ ≤
      ∫⁻ x in Icc (0 : Fin n → ℝ) 1, ‖s - eval (fun i => (x i : ℂ)) f‖ₑ⁻¹ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
  by_cases h : s - eval (fun i => (x i : ℂ)) f = 0
  · rw [h]; simp
  · rw [enorm_inv h]

open Real in
/-- **Lemma A** (paper, Lemma 4.6), as stated in `Problem26.Claims`. -/
theorem lemmaA (n : ℕ) : LemmaA n := by
  intro f hf ρ θ₁ θ₂ hρ
  set Q := Icc (0 : Fin n → ℝ) 1
  set A : ℝ≥0∞ := ENNReal.ofReal (12 * π) + ENNReal.ofReal (4 * π) * ENNReal.ofReal |Real.log ρ|
  set B : ℝ≥0∞ := ENNReal.ofReal (4 * π)
  set fx : (Fin n → ℝ) → ℂ := fun x => eval (fun i => (x i : ℂ)) f
  have hfx : Measurable fx := measurable_eval_real f
  set k : ℂ → (Fin n → ℝ) → ℝ≥0∞ := fun s x => ‖s‖ₑ⁻¹ * ‖s - fx x‖ₑ⁻¹
  have hk : Measurable (Function.uncurry k) :=
    (measurable_fst.enorm.inv).mul ((measurable_fst.sub (hfx.comp measurable_snd)).enorm.inv)
  set T : ℝ≥0∞ := ENNReal.ofReal (max 1 ρ) * ∫⁻ x in Q, (A + B * Lg (fx x))
  have hT : T < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [lintegral_add_left measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ?_ isCompact_Icc.measure_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
    · exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    · rw [volume_restrict_cube]; exact lintegral_Lg_mv n f hf
  have hbound : ∀ w ∈ Ioc (0:ℝ) 1,
      ∫⁻ s in sector ρ θ₁ θ₂, ‖mellinIntegrand f w s‖ₑ ≤ T := by
    intro w hw
    calc ∫⁻ s in sector ρ θ₁ θ₂, ‖mellinIntegrand f w s‖ₑ
        ≤ ∫⁻ s in sector ρ θ₁ θ₂, ENNReal.ofReal (max 1 ρ) * ∫⁻ x in Q, k s x := by
          refine setLIntegral_mono' (measurableSet_sector _ _ _) (fun s hs => ?_)
          have hs0 : s ≠ 0 := norm_pos_iff.1 hs.1
          have hsρ : ‖s‖ < ρ := hs.2.1
          unfold mellinIntegrand
          rw [enorm_mul]
          calc _ ≤ (ENNReal.ofReal (max 1 ρ) * ‖s‖ₑ⁻¹) * ∫⁻ x in Q, ‖s - fx x‖ₑ⁻¹ :=
                mul_le_mul' (norm_coef_le hw hs0 hsρ) (enorm_PhiReal_le f s)
            _ = _ := by
              rw [mul_assoc, ← lintegral_const_mul' _ _
                (ENNReal.inv_ne_top.2 (enorm_ne_zero.2 hs0))]
      _ ≤ ∫⁻ s in Metric.ball (0:ℂ) ρ, ENNReal.ofReal (max 1 ρ) * ∫⁻ x in Q, k s x := by
          refine lintegral_mono_set (fun s hs => ?_)
          simpa using hs.2.1
      _ = ENNReal.ofReal (max 1 ρ) * ∫⁻ x in Q, ∫⁻ s in Metric.ball (0:ℂ) ρ, k s x := by
          rw [lintegral_const_mul _ hk.lintegral_prod_right,
            lintegral_lintegral_swap hk.aemeasurable]
      _ ≤ T := by
          exact mul_le_mul' le_rfl (lintegral_mono fun x => K_bound ρ (fx x))
  refine ⟨T.toReal, fun w hw => ⟨⟨(measurable_mellinIntegrand f w).aestronglyMeasurable,
    (hbound w hw).trans_lt hT⟩, ?_⟩⟩
  unfold mellinB
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hT.ne ?_)
  simp_rw [ofReal_norm]
  exact hbound w hw

end Problem26.LemmaAProof

namespace Problem26.Route

/-- `R_KZ_of_route` with Lemma A supplied. Not used in the main proof. -/
theorem R_KZ_of_thimbleMellin {n : ℕ} (h : ThimbleMellin n) : R_KZ n :=
  R_KZ_of_route ⟨LemmaAProof.lemmaA n, h⟩

end Problem26.Route

end

#print axioms Problem26.LemmaAProof.lintegral_Lg_mv
#print axioms Problem26.LemmaAProof.K_bound
#print axioms Problem26.LemmaAProof.lemmaA
#print axioms Problem26.Route.R_KZ_of_thimbleMellin
