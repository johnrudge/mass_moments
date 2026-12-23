module

public import Problem26.Thimble.S2Taylor

/-!
# S2: the lift `V_j = -χ(f) f m_j² conj(∂_j f) / max(D², c)` and the Euler map (paper, (9.3))
-/

open MvPolynomial Filter Topology Set Metric
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace Problem26.Thimble.S2

variable {n : ℕ}

/-- `D²`. -/
def D2 (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : ℝ :=
  ∑ j, (weight (z j) * ‖MvPolynomial.eval z (pderiv j f)‖) ^ 2

theorem D2_nonneg (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : 0 ≤ D2 f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Dfun_sq (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : Dfun f z ^ 2 = D2 f z :=
  Real.sq_sqrt (D2_nonneg f z)

/-- The lift (with `max(D², c)` in the denominator, so it is globally continuous). -/
def field (f : MvPolynomial (Fin n) ℂ) (χ : ℂ → ℝ) (c : ℝ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j => -((χ (ev f z) : ℂ) * ev f z * ((weight (z j) ^ 2 : ℝ) : ℂ) *
    (starRingEnd ℂ) (MvPolynomial.eval z (pderiv j f))) / ((max (D2 f z) c : ℝ) : ℂ)

/-- The Euler map `z ↦ z + hV(z)`. -/
def euler (f : MvPolynomial (Fin n) ℂ) (χ : ℂ → ℝ) (c h : ℝ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j => z j + (h : ℂ) * field f χ c z j

theorem weight_nonneg (w : ℂ) : 0 ≤ weight w := le_min (norm_nonneg _) (norm_nonneg _)

theorem weight_le (w : ℂ) : weight w ≤ ‖w‖ := min_le_left _ _

theorem weight_flat {w : ℂ} (h : w = 0 ∨ w = 1) : weight w = 0 := by
  rcases h with rfl | rfl <;> simp [weight]

theorem continuous_weight : Continuous weight := by unfold weight; fun_prop

theorem continuous_D2 (f : MvPolynomial (Fin n) ℂ) : Continuous (D2 f) := by
  unfold D2
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_weight.comp (continuous_apply j)).mul
    (MvPolynomial.continuous_eval _).norm).pow 2

theorem field_flat (f : MvPolynomial (Fin n) ℂ) (χ : ℂ → ℝ) (c : ℝ) {z : Fin n → ℂ} {j : Fin n}
    (h : z j = 0 ∨ z j = 1) : field f χ c z j = 0 := by
  simp [field, weight_flat h]

theorem euler_flat (f : MvPolynomial (Fin n) ℂ) (χ : ℂ → ℝ) (c h : ℝ) {z : Fin n → ℂ} {j : Fin n}
    (hz : z j = 0 ∨ z j = 1) : euler f χ c h z j = z j := by
  simp [euler, field_flat f χ c hz]

theorem iterate_euler_flat (f : MvPolynomial (Fin n) ℂ) (χ : ℂ → ℝ) (c h : ℝ) (K : ℕ)
    {z : Fin n → ℂ} {j : Fin n} (hz : z j = 0 ∨ z j = 1) : (euler f χ c h)^[K] z j = z j := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Function.iterate_succ_apply', euler_flat f χ c h (by rw [ih]; exact hz), ih]

theorem continuous_field (f : MvPolynomial (Fin n) ℂ) {χ : ℂ → ℝ} (hχ : Continuous χ) {c : ℝ}
    (hc : 0 < c) : Continuous (field f χ c) := by
  refine continuous_pi fun j => ?_
  unfold field
  have hev : Continuous (fun z : Fin n → ℂ => ev f z) := MvPolynomial.continuous_eval _
  refine Continuous.div ?_ ?_ fun z => ?_
  · refine Continuous.neg (Continuous.mul (Continuous.mul (Continuous.mul ?_ hev) ?_) ?_)
    · exact Complex.continuous_ofReal.comp (hχ.comp hev)
    · exact Complex.continuous_ofReal.comp ((continuous_weight.comp (continuous_apply j)).pow 2)
    · exact Complex.continuous_conj.comp (MvPolynomial.continuous_eval _)
  · exact Complex.continuous_ofReal.comp ((continuous_D2 f).max continuous_const)
  · have : 0 < max (D2 f z) c := lt_max_of_lt_right hc
    exact_mod_cast this.ne'

theorem continuous_euler (f : MvPolynomial (Fin n) ℂ) {χ : ℂ → ℝ} (hχ : Continuous χ) {c : ℝ}
    (hc : 0 < c) (h : ℝ) : Continuous (euler f χ c h) := by
  refine continuous_pi fun j => ?_
  unfold euler
  exact (continuous_apply j).add (continuous_const.mul
    ((continuous_apply j).comp (continuous_field f hχ hc)))

/-- `df(V) = -χ(f) f`. -/
theorem dpoly_field (f : MvPolynomial (Fin n) ℂ) (χ : ℂ → ℝ) {c : ℝ} (hc : 0 < c)
    (z : Fin n → ℂ) (hsupp : χ (ev f z) ≠ 0 → c ≤ D2 f z) :
    ∑ j, MvPolynomial.eval z (pderiv j f) * field f χ c z j = -((χ (ev f z) : ℂ) * ev f z) := by
  by_cases h0 : χ (ev f z) = 0
  · simp [field, h0]
  have hD := hsupp h0
  have hM : max (D2 f z) c = D2 f z := max_eq_left hD
  have hDpos : (D2 f z : ℂ) ≠ 0 := by exact_mod_cast (hc.trans_le hD).ne'
  have hterm : ∀ j, MvPolynomial.eval z (pderiv j f) * field f χ c z j =
      -((χ (ev f z) : ℂ) * ev f z) / (D2 f z : ℂ) *
        (((weight (z j) * ‖MvPolynomial.eval z (pderiv j f)‖) ^ 2 : ℝ) : ℂ) := by
    intro j
    simp only [field, hM]
    have := Complex.mul_conj' (MvPolynomial.eval z (pderiv j f))
    push_cast
    rw [mul_pow, ← this]
    field_simp
  simp only [hterm]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum]
  change -((χ (ev f z) : ℂ) * ev f z) / (D2 f z : ℂ) * (D2 f z : ℂ) = _
  field_simp

/-- Linear growth `|V(z)| ≤ (B/c₁) |z|`. -/
theorem norm_field_le (f : MvPolynomial (Fin n) ℂ) {χ : ℂ → ℝ} (hχ0 : ∀ s, 0 ≤ χ s)
    (hχ1 : ∀ s, χ s ≤ 1) {c₁ B : ℝ} (hc₁ : 0 < c₁) (z : Fin n → ℂ)
    (hsupp : χ (ev f z) ≠ 0 → c₁ ^ 2 ≤ D2 f z ∧ ‖ev f z‖ ≤ B) (hB : 0 ≤ B) :
    ‖field f χ (c₁ ^ 2) z‖ ≤ B / c₁ * ‖z‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun j => ?_
  by_cases h0 : χ (ev f z) = 0
  · simp only [field, h0]; simp; positivity
  obtain ⟨hD, hfB⟩ := hsupp h0
  have hDpos : 0 < D2 f z := (by positivity : 0 < c₁ ^ 2).trans_le hD
  have hM : max (D2 f z) (c₁ ^ 2) = D2 f z := max_eq_left hD
  set w := weight (z j)
  set a := ‖MvPolynomial.eval z (pderiv j f)‖
  have hw0 : 0 ≤ w := weight_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hterm : (w * a) ^ 2 ≤ D2 f z := by
    unfold D2
    exact Finset.single_le_sum (f := fun i => (weight (z i) * ‖MvPolynomial.eval z (pderiv i f)‖) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have hac : w * a * c₁ ≤ D2 f z := by nlinarith [sq_nonneg (w * a - c₁)]
  have hnorm : ‖field f χ (c₁ ^ 2) z j‖ = χ (ev f z) * ‖ev f z‖ * (w ^ 2 * a) / D2 f z := by
    simp only [field, hM, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_conj, abs_of_nonneg (hχ0 _), abs_of_nonneg hDpos.le]
    rw [abs_of_nonneg (pow_nonneg (weight_nonneg _) 2)]
    ring
  rw [hnorm, div_le_iff₀ hDpos]
  have hzj : w ≤ ‖z‖ := (weight_le _).trans (norm_le_pi_norm z j)
  have h1 : χ (ev f z) * ‖ev f z‖ ≤ B := by
    have := hχ1 (ev f z)
    have := norm_nonneg (ev f z)
    nlinarith [hχ0 (ev f z)]
  have h2 : χ (ev f z) * ‖ev f z‖ * (w ^ 2 * a) ≤ B * (w * (w * a)) := by
    have : w ^ 2 * a = w * (w * a) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : B * (w * (w * a)) * c₁ ≤ B * w * D2 f z := by
    have := mul_le_mul_of_nonneg_left hac (mul_nonneg hB hw0)
    nlinarith
  have h4 : B * w * D2 f z ≤ B * ‖z‖ * D2 f z := by
    have := mul_le_mul_of_nonneg_left hzj hB
    exact mul_le_mul_of_nonneg_right this hDpos.le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
  nlinarith

/-! ## Semialgebraicity -/

theorem sa_euler (f : MvPolynomial (Fin n) ℂ) (hf : QbarCoeffs f) {χ : ℂ → ℝ} (hχ : Geo.SA ∅ χ)
    (c h : ℚ) : Geo.SA ∅ (euler f χ (c : ℝ) (h : ℝ)) := by
  have hq : ∀ d, IsAlgebraic ℚ (f.coeff d) := fun d => mem_algebraicClosure_iff.1 (hf d)
  have h1 : Geo.SA ∅ (fun z : Fin n → ℂ => MvPolynomial.eval z f) := Problem26.S1.sa_eval_poly hq
  have h2 : ∀ j, Geo.SA ∅ (fun z : Fin n → ℂ => MvPolynomial.eval z (pderiv j f)) := fun j =>
    Problem26.S1.sa_eval_poly (Problem26.S1.isAlgebraic_coeff_pderiv hq j)
  unfold euler field D2 weight ev
  sadef

theorem sa_iterate {X : Type*} [Geo.SACoord X] {g : X → X} (hg : Geo.SA ∅ g) (K : ℕ) :
    Geo.SA ∅ g^[K] := by
  induction K with
  | zero => exact Geo.SA.self
  | succ K ih =>
    rw [Function.iterate_succ]
    exact Geo.SA.comp (g := g^[K]) (f := g) ih hg

end Problem26.Thimble.S2

end
