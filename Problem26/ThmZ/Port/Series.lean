module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Absolutely convergent power series at a point

`HasSumAt S w f`: the power series `S ∈ ℂ⟦X⟧` converges absolutely at `w` with sum `f`. It is used
in `ThmZ/Port/Analytic.lean` and `ThmZ/Tame.lean`. The series `inv_affine` and the uniqueness
statement `coeff_unique` are not used elsewhere.

Closure properties: sums, finite sums, products (Cauchy product), finite products, multiplication
by `X^m` (shift) and by constants; explicit series for `exp(λ w)` and `1/(α w + e)`.
-/

open PowerSeries Filter Topology
open scoped Nat

@[expose] public section
noncomputable section

namespace Problem26.ThmZ.Port

/-- `S` converges absolutely at `w`, with sum `f`. -/
def HasSumAt (S : PowerSeries ℂ) (w f : ℂ) : Prop :=
  Summable (fun k => ‖coeff k S‖ * ‖w‖ ^ k) ∧ HasSum (fun k => coeff k S * w ^ k) f

namespace HasSumAt

variable {S T : PowerSeries ℂ} {w f g : ℂ}

lemma norm_term (S : PowerSeries ℂ) (w : ℂ) (k : ℕ) :
    ‖coeff k S * w ^ k‖ = ‖coeff k S‖ * ‖w‖ ^ k := by rw [norm_mul, norm_pow]

lemma add (hS : HasSumAt S w f) (hT : HasSumAt T w g) : HasSumAt (S + T) w (f + g) := by
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hS.1.add hT.1)
    simp only [map_add]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  · simpa [add_mul] using hS.2.add hT.2

lemma zero (w : ℂ) : HasSumAt 0 w 0 := ⟨by simp, by simp⟩

lemma one (w : ℂ) : HasSumAt 1 w 1 := by
  refine ⟨?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    simp only [Finset.mem_singleton] at hk
    simp [coeff_one, hk]
  · have : (fun k => coeff k (1 : PowerSeries ℂ) * w ^ k) = fun k => if k = 0 then 1 else 0 := by
      funext k; by_cases hk : k = 0 <;> simp [coeff_one, hk]
    rw [this]
    exact hasSum_ite_eq 0 1

lemma const_mul (hS : HasSumAt S w f) (r : ℂ) : HasSumAt (C r * S) w (r * f) := by
  refine ⟨?_, ?_⟩
  · simpa [coeff_C_mul, mul_assoc] using hS.1.mul_left ‖r‖
  · simpa [coeff_C_mul, mul_assoc] using hS.2.mul_left r

lemma sum {α : Type*} (s : Finset α) {S : α → PowerSeries ℂ} {f : α → ℂ}
    (h : ∀ x ∈ s, HasSumAt (S x) w (f x)) : HasSumAt (∑ x ∈ s, S x) w (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero w
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- **Cauchy product.** -/
lemma mul (hS : HasSumAt S w f) (hT : HasSumAt T w g) : HasSumAt (S * T) w (f * g) := by
  have hS' : Summable (fun k => ‖coeff k S * w ^ k‖) := by simpa [norm_term] using hS.1
  have hT' : Summable (fun k => ‖coeff k T * w ^ k‖) := by simpa [norm_term] using hT.1
  have hterm : ∀ n : ℕ, coeff n (S * T) * w ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (coeff kl.1 S * w ^ kl.1) * (coeff kl.2 T * w ^ kl.2) := by
    intro n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]; ring
  refine ⟨?_, ?_⟩
  · -- domination by the Cauchy product of the norm series
    have hR := summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun k => ‖coeff k S‖ * ‖w‖ ^ k) (g := fun k => ‖coeff k T‖ * ‖w‖ ^ k)
      (by simpa using hS.1) (by simpa using hT.1)
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun n => ?_) hR
    rw [← norm_term, hterm n]
    refine (norm_sum_le _ _).trans (le_trans ?_ (Real.le_norm_self _))
    refine Finset.sum_le_sum fun kl _ => ?_
    rw [norm_mul, norm_term, norm_term]
  · have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hS' hT'
    have hsum := summable_norm_sum_mul_antidiagonal_of_summable_norm hS' hT'
    rw [hS.2.tsum_eq, hT.2.tsum_eq] at h
    have : (fun n => coeff n (S * T) * w ^ n) = fun n =>
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (coeff kl.1 S * w ^ kl.1) * (coeff kl.2 T * w ^ kl.2) :=
      funext hterm
    rw [this, h]
    exact hsum.of_norm.hasSum

lemma prod {α : Type*} (s : Finset α) {S : α → PowerSeries ℂ} {f : α → ℂ}
    (h : ∀ x ∈ s, HasSumAt (S x) w (f x)) : HasSumAt (∏ x ∈ s, S x) w (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one w
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self x s)).mul (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

lemma X_pow (m : ℕ) (w : ℂ) : HasSumAt (X ^ m) w (w ^ m) := by
  refine ⟨?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {m}) fun k hk => ?_
    simp only [Finset.mem_singleton] at hk
    simp [coeff_X_pow, hk]
  · have : (fun k => coeff k (X ^ m : PowerSeries ℂ) * w ^ k) =
        fun k => if k = m then w ^ m else 0 := by
      funext k; by_cases hk : k = m <;> simp [coeff_X_pow, hk]
    rw [this]
    exact hasSum_ite_eq m _

/-- `exp(λ w) = ∑ λ^k w^k / k!`. -/
lemma exp (lam w : ℂ) :
    HasSumAt (PowerSeries.mk fun k => lam ^ k / k !) w (Complex.exp (lam * w)) := by
  refine ⟨?_, ?_⟩
  · have := Real.summable_pow_div_factorial (‖lam‖ * ‖w‖)
    refine this.congr fun k => ?_
    simp [norm_pow, mul_pow]; ring
  · have h := NormedSpace.expSeries_div_hasSum_exp (lam * w)
    rw [← Complex.exp_eq_exp_ℂ] at h
    refine h.congr_fun fun k => ?_
    simp [coeff_mk, mul_pow]; ring

/-- `1/(α w + e) = ∑ (1/e) (-α/e)^k w^k` for `‖α w‖ < ‖e‖`. -/
lemma inv_affine {α e w : ℂ} (he : e ≠ 0) (hw : ‖α * w‖ < ‖e‖) :
    HasSumAt (PowerSeries.mk fun k => e⁻¹ * (-α / e) ^ k) w (α * w + e)⁻¹ := by
  have hq : ‖(-α / e) * w‖ < 1 := by
    rw [norm_mul, norm_div, norm_neg, div_mul_eq_mul_div, div_lt_one (norm_pos_iff.2 he),
      ← norm_mul]
    exact hw
  refine ⟨?_, ?_⟩
  · have := summable_geometric_of_lt_one (norm_nonneg _) hq
    refine (this.mul_left ‖e⁻¹‖).congr fun k => ?_
    simp [coeff_mk, norm_pow, mul_pow]; ring
  · have h := (hasSum_geometric_of_norm_lt_one hq).mul_left e⁻¹
    have hval : e⁻¹ * (1 - -α / e * w)⁻¹ = (α * w + e)⁻¹ := by
      have : (1 - -α / e * w) = (α * w + e) / e := by field_simp; ring
      rw [this, inv_div]; field_simp
    rw [hval] at h
    refine h.congr_fun fun k => ?_
    simp [coeff_mk, mul_pow]; ring

/-- Uniqueness of coefficients: two absolutely convergent power series with the same sums on a
punctured disc have the same coefficients. -/
lemma coeff_unique {S T : PowerSeries ℂ} {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ}
    (hS : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → HasSumAt S w (F w))
    (hT : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → HasSumAt T w (F w)) : S = T := by
  -- the difference has zero sum on the punctured disc
  set D := S - T
  have hD : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → HasSumAt D w 0 := by
    intro w h1 h2
    have := (hS w h1 h2).add ((hT w h1 h2).const_mul (-1))
    simpa [D, sub_eq_add_neg, neg_one_mul, map_neg] using this
  -- build the formal multilinear series and use the identity principle for power series
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k => coeff k D)
  have hρ2 : (0 : ℝ) ≤ ρ / 2 := by positivity
  have hw : (0 : ℝ) < ‖((ρ / 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; positivity
  have hw2 : ‖((ρ / 2 : ℝ) : ℂ)‖ < ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have hr : ((Real.toNNReal (ρ / 2) : NNReal) : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_summable_norm ?_
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hD _ hw hw2).1
    rw [FormalMultilinearSeries.ofScalars_norm_eq_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ρ / 2)]
    rw [Real.coe_toNNReal _ hρ2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · exact mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos hk)
  have hpos : (0 : ENNReal) < ((Real.toNNReal (ρ / 2) : NNReal) : ENNReal) :=
    ENNReal.coe_pos.2 (Real.toNNReal_pos.2 (by linarith))
  have hball := p.hasFPowerSeriesOnBall (lt_of_lt_of_le hpos hr)
  have hfs : HasFPowerSeriesAt p.sum p 0 := hball.hasFPowerSeriesAt
  have hsumeq : ∀ z : ℂ, p.sum z = ∑' k, coeff k D * z ^ k := by
    intro z
    have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) (fun k => coeff k D) z
    rw [FormalMultilinearSeries.ofScalarsSum] at this
    rw [this]
    exact tsum_congr fun k => by rw [smul_eq_mul]
  -- `p.sum` vanishes near `0`
  have hev : p.sum =ᶠ[𝓝 0] 0 := by
    have : Metric.ball (0 : ℂ) (ρ / 2) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [this] with z hz
    rw [hsumeq, Pi.zero_apply]
    by_cases hz0 : z = 0
    · subst hz0
      rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
      have h0 : coeff 0 D = 0 := by
        -- `coeff 0 D` is the limit of the (vanishing) sums
        have hc : ContinuousAt p.sum 0 := hfs.continuousAt
        have hlim : Tendsto p.sum (𝓝[≠] 0) (𝓝 0) := by
          refine tendsto_nhds_of_eventually_eq ?_
          have : Metric.ball (0 : ℂ) (ρ / 2) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 (by positivity)
          filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with y hy hy0
          rw [hsumeq]
          have hy1 : 0 < ‖y‖ := norm_pos_iff.2 hy0
          have hy2 : ‖y‖ < ρ := by rw [Metric.mem_ball, dist_zero_right] at hy; linarith
          exact (hD y hy1 hy2).2.tsum_eq
        have h1 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim
        rw [hsumeq, tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])] at h1
        simpa using h1
      simp [h0]
    · have hy1 : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hy2 : ‖z‖ < ρ := by rw [Metric.mem_ball, dist_zero_right] at hz; linarith
      exact (hD z hy1 hy2).2.tsum_eq
  have hzero : p = 0 := hfs.eq_zero_of_eventually hev
  ext k
  have h1 := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q k (fun _ => 1)) hzero
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h1
  simpa [D, sub_eq_zero] using h1

end HasSumAt

end Problem26.ThmZ.Port
