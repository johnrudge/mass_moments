module

public import SemialgMoments.New.WeightsGamma
public import SemialgMoments.AlgThm
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The exceptional set `Y₁` (paper, `ex:Y1`)

`Σ_m L_a(f^m) t^m/m! = ∏ (1-c_i t)^{-a_i}` for `f = Σ c_i x_i`, and `Y₁` is the union of the
hyperplanes `Σ_{i∈I} a_i = 0`, `∅ ≠ I ⊆ {1,…,n}`.
-/

open MvPolynomial
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {n : ℕ}

/-- `f = Σ c_i x_i`. -/
def weightLinForm (c : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ i, C (c i) * X i

/-- The power series `(1-ct)^{-a} = Σ (a)_k c^k t^k/k!`. -/
def powSer (a c : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => rising a k * c ^ k / (k ! : ℂ)

theorem gammaL_linForm (a c : Fin n → ℂ) (m : ℕ) :
    gammaL a (weightLinForm c ^ m) / (m ! : ℂ) = PowerSeries.coeff m (∏ i, powSer (a i) (c i)) := by
  classical
  rw [PowerSeries.coeff_prod, weightLinForm, Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.sum_div]
  refine Finset.sum_bij' (fun k _ => Finsupp.equivFunOnFinite.symm k) (fun l _ => ⇑l)
    (fun k hk => ?_) (fun l hl => ?_) (fun k _ => rfl) (fun l _ => by ext; rfl) fun k hk => ?_
  · exact Finset.mem_finsuppAntidiag.2 ⟨(Finset.mem_piAntidiag.1 hk).1, Finset.subset_univ _⟩
  · exact Finset.mem_piAntidiag.2 ⟨(Finset.mem_finsuppAntidiag.1 hl).1, fun i _ =>
      Finset.mem_univ i⟩
  · have hs : ∑ i, k i = m := (Finset.mem_piAntidiag.1 hk).1
    have h1 : ((Nat.multinomial Finset.univ k : ℕ) : MvPolynomial (Fin n) ℂ) *
        ∏ i, (C (c i) * X i) ^ k i = monomial (Finsupp.equivFunOnFinite.symm k)
          ((Nat.multinomial Finset.univ k : ℂ) * ∏ i, c i ^ k i) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), C_mul, map_natCast, map_prod,
        mul_assoc, ← Finset.prod_mul_distrib]
      simp only [mul_pow, C_pow, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [h1, gammaL_monomial]
    simp only [powSer, PowerSeries.coeff_mk, Finsupp.equivFunOnFinite_symm_apply_apply]
    have h2 := Nat.multinomial_spec Finset.univ k
    rw [hs] at h2
    have h3 : (∏ i, ((k i)! : ℂ)) * (Nat.multinomial Finset.univ k : ℂ) = (m ! : ℂ) := by
      exact_mod_cast h2
    have h4 : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have h5 : (∏ i, ((k i)! : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast Nat.factorial_ne_zero _
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, div_eq_div_iff h4 h5, ← h3]
    ring

/-! ### The analytic identity -/

theorem rising_div_factorial (a : ℂ) (k : ℕ) : rising a k / (k ! : ℂ) = Ring.choose (a + k - 1) k := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a k
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  have h4 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [Ring.choose, show a + k - 1 - k + 1 = a by ring, rising, ← h, mul_div_cancel_left₀ _ h4]

theorem ev_powSer (a c t : ℂ) (h : ‖c * t‖ < 1) : Ev (powSer a c) t ((1 - c * t) ^ (-a)) := by
  have h1 := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum (y := c * t) (by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff]; exact h)
  have h2 : HasSum (fun k => PowerSeries.coeff k (powSer a c) * t ^ k) ((1 - c * t) ^ (-a)) := by
    rw [zero_add, one_div, ← Complex.cpow_neg] at h1
    refine h1.congr_fun fun k => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, powSer, PowerSeries.coeff_mk,
      ← rising_div_factorial, smul_eq_mul, mul_pow]
    ring
  exact ⟨h2.summable.norm, h2⟩

/-- `Σ_m L_a(f^m) t^m/m! = ∏ (1-c_i t)^{-a_i}` for `f = Σ c_i x_i` and `|c_i t| < 1`. -/
theorem gammaL_linForm_hasSum (a c : Fin n → ℂ) (t : ℂ) (h : ∀ i, ‖c i * t‖ < 1) :
    HasSum (fun m => gammaL a (weightLinForm c ^ m) * (t ^ m / (m ! : ℂ)))
      (∏ i, (1 - c i * t) ^ (-a i)) := by
  classical
  have key : ∀ s : Finset (Fin n), Ev (∏ i ∈ s, powSer (a i) (c i)) t
      (∏ i ∈ s, (1 - c i * t) ^ (-a i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Ev.one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact (ev_powSer _ _ _ (h i)).mul ih
  refine (key Finset.univ).2.congr_fun fun m => ?_
  rw [← gammaL_linForm]; ring

/-! ### The logarithmic derivative -/

/-- `a c/(1-ct)`. -/
def logSer (a c : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => a * c ^ (k + 1)

theorem derivative_powSer (a c : ℂ) :
    PowerSeries.derivative (R := ℂ) (powSer a c) = powSer a c * logSer a c := by
  have hu : (1 - PowerSeries.C c * PowerSeries.X : PowerSeries ℂ) ≠ 0 := fun h => by
    have := congrArg (PowerSeries.constantCoeff (R := ℂ)) h
    simp at this
  have h1 : (1 - PowerSeries.C c * PowerSeries.X) * logSer a c = PowerSeries.C (a * c) := by
    ext k
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    cases k with
    | zero => simp [logSer]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
      simp [logSer]; ring
  have h2 : (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative (R := ℂ) (powSer a c) =
      PowerSeries.C (a * c) * powSer a c := by
    have hp : ∀ k : ℕ, rising a (k + 1) * c ^ (k + 1) / ((k + 1)! : ℂ) * (k + 1) =
        (a + k) * c * (rising a k * c ^ k / (k ! : ℂ)) := by
      intro k
      have h4 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have h5 : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
      rw [rising_succ, Nat.factorial_succ]; push_cast; field_simp; ring
    ext k
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    cases k with
    | zero =>
      have := hp 0
      simp only [PowerSeries.coeff_derivative, powSer, PowerSeries.coeff_mk,
        PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]
      rw [this]; push_cast; ring
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [PowerSeries.coeff_derivative, powSer, PowerSeries.coeff_mk]
      have h1 := hp k
      have h2 := hp (k + 1)
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      have h3 : rising a (k + 1) * c ^ (k + 1) / ((k + 1)! : ℂ) * (k + 1) =
        (a + k) * c * (rising a k * c ^ k / (k ! : ℂ)) := h1
      rw [← h3]; ring
  refine mul_left_cancel₀ hu ?_
  rw [h2, mul_left_comm, h1, mul_comm]

theorem derivative_prod_powSer (a c : Fin n → ℂ) (s : Finset (Fin n)) :
    PowerSeries.derivative (R := ℂ) (∏ i ∈ s, powSer (a i) (c i)) =
      (∏ i ∈ s, powSer (a i) (c i)) * ∑ i ∈ s, logSer (a i) (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz, ih, derivative_powSer]
    simp only [smul_eq_mul]; ring

theorem constantCoeff_prod_powSer (a c : Fin n → ℂ) :
    PowerSeries.constantCoeff (∏ i, powSer (a i) (c i)) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powSer, PowerSeries.coeff_mk]
  simp [rising_zero]

/-- `L_a(f^m) = 0` for all `m ≥ 1` if and only if `Σ a_i c_i^{k+1} = 0` for all `k ≥ 0`. -/
theorem gammaL_linForm_vanish_iff (a c : Fin n → ℂ) :
    (∀ m ≥ 1, gammaL a (weightLinForm c ^ m) = 0) ↔ ∀ k : ℕ, ∑ i, a i * c i ^ (k + 1) = 0 := by
  have h1 : (∀ m ≥ 1, gammaL a (weightLinForm c ^ m) = 0) ↔ ∏ i, powSer (a i) (c i) = 1 := by
    constructor
    · intro h
      ext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_prod_powSer]; simp
      · rw [← gammaL_linForm, h m hm, PowerSeries.coeff_one, ite_eq_right (by omega), zero_div]
    · intro h m hm
      have h2 := gammaL_linForm a c m
      rw [h, PowerSeries.coeff_one, ite_eq_right (by omega), div_eq_zero_iff] at h2
      exact h2.resolve_right (by exact_mod_cast Nat.factorial_ne_zero m)
  have h2 : (∀ k : ℕ, ∑ i, a i * c i ^ (k + 1) = 0) ↔ ∑ i, logSer (a i) (c i) = 0 := by
    rw [PowerSeries.ext_iff]
    simp only [map_sum, logSer, PowerSeries.coeff_mk, map_zero]
  rw [h1, h2]
  have h3 := derivative_prod_powSer a c Finset.univ
  constructor
  · intro h
    rw [h, PowerSeries.derivative_one, one_mul] at h3
    exact h3.symm
  · intro h
    rw [h, mul_zero] at h3
    refine PowerSeries.derivative.ext (by rw [h3, PowerSeries.derivative_one]) ?_
    rw [constantCoeff_prod_powSer, map_one]

theorem exists_linForm {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous 1) :
    ∃ c, f = weightLinForm c := by
  have h : f ∈ homogeneousSubmodule (Fin n) ℂ 1 := hf
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by simp only [weightLinForm, C_mul']⟩

theorem linForm_isHomogeneous (c : Fin n → ℂ) : (weightLinForm c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem linForm_ne_zero {c : Fin n → ℂ} (hc : c ≠ 0) : weightLinForm c ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  intro h
  have h1 := congrArg (eval (Pi.single i 1)) h
  rw [weightLinForm, map_sum, Finset.sum_eq_single i, map_zero] at h1
  · exact hi (by simpa using h1)
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

/-- **`ex:Y1`.** `Y₁` is the union of the hyperplanes `Σ_{i∈I} a_i = 0`, `I ≠ ∅`. -/
theorem gammaY_one (n : ℕ) :
    gammaY n 1 = {a | ∃ I : Finset (Fin n), I.Nonempty ∧ ∑ i ∈ I, a i = 0} := by
  classical
  ext a
  constructor
  · rintro ⟨f, hf0, hf, h⟩
    obtain ⟨c, rfl⟩ := exists_linForm hf
    have h1 := (gammaL_linForm_vanish_iff a c).1 h
    obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf0 (by simp [weightLinForm, hcon])
    -- `Σ a_i c_i p(c_i) = 0` for all polynomials `p`
    have h2 : ∀ p : Polynomial ℂ, ∑ i, a i * c i * p.eval (c i) = 0 := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
      | monomial k r =>
        have := h1 k
        calc _ = r * ∑ i, a i * c i ^ (k + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Polynomial.eval_monomial]; ring
          _ = 0 := by rw [this, mul_zero]
    let p : Polynomial ℂ := ∏ z ∈ (Finset.univ.image c).erase (c i₀), (Polynomial.X - Polynomial.C z)
    have hp0 : p.eval (c i₀) ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun z hz => ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.2 (Finset.ne_of_mem_erase hz).symm
    have hp1 : ∀ i, c i ≠ c i₀ → p.eval (c i) = 0 := by
      intro i hi
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_image_of_mem c
        (Finset.mem_univ i)⟩) ?_
      simp
    refine ⟨Finset.univ.filter fun i => c i = c i₀, ⟨i₀, by simp⟩, ?_⟩
    have h3 : (∑ i with c i = c i₀, a i) * (c i₀ * p.eval (c i₀)) = 0 := by
      rw [← h2 p, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [hi]; ring
      · rw [hp1 i hi, mul_zero]
    exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero hi₀ hp0)
  · rintro ⟨I, ⟨i, hi⟩, hI⟩
    refine ⟨weightLinForm fun i => if i ∈ I then 1 else 0, linForm_ne_zero fun h => ?_,
      linForm_isHomogeneous _, (gammaL_linForm_vanish_iff _ _).2 fun k => ?_⟩
    · have := congrFun h i
      simp [hi] at this
    · simpa [ite_pow, Finset.sum_ite_mem] using hI

/-- `Y₁` has no point in `ℝ_{>0}ⁿ`. -/
theorem pos_notMem_gammaY_one {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    (fun i => (a i : ℂ)) ∉ gammaY n 1 := by
  rw [gammaY_one]
  rintro ⟨I, hI, h⟩
  beta_reduce at h
  have h1 : ∑ i ∈ I, a i = 0 := by exact_mod_cast h
  exact (Finset.sum_pos (fun i _ => ha i) hI).ne' h1

end SemialgMoments

end
