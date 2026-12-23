module

public import SemialgMoments.New.WeightsJacobi
public import SemialgMoments.Factorial

/-!
# Gamma weights with rational exponents (paper, `cor:dirichlet`)

`L_a(x^β) = ∏ (a_i)_{β_i}`. On homogeneous polynomials of degree `e`, `L_a` is, up to a non-zero
factor, the integral over the solid simplex `{τ ≥ 0, Σ τ_i ≤ 1}` with weight `∏ τ_i^{a_i-1}`. In the
stick-breaking coordinates `τ_i = x_i ∏_{j<i} (1-x_j)` the weight is the Jacobi weight with exponents
`a_i` and `1 + Σ_{j>i} a_j`, and `cor:jacobi` applies. (The paper uses the face `Σ τ_i = 1`.)
-/

open MeasureTheory Set MvPolynomial Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {n : ℕ}

theorem gammaL_monomial (a : Fin n → ℂ) (β : Fin n →₀ ℕ) (c : ℂ) :
    gammaL a (monomial β c) = c * ∏ i, rising (a i) (β i) := by
  have h : gammaL a (monomial β 1) = ∏ i, rising (a i) (β i) := by
    have := (MvPolynomial.basisMonomials (Fin n) ℂ).constr_basis ℂ
      (fun β => ∏ i, rising (a i) (β i)) β
    rw [coe_basisMonomials] at this
    rw [gammaL, this]
  rw [← h, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-! ### Stick breaking in `n` variables -/

/-- `f ↦ f(τ)`, `τ_i = x_i ∏_{j<i} (1-x_j)`. -/
def stickF (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  ((rename (oneBlock n).symm).comp (stick (n := fun _ : Fin 1 => n))).comp (rename (oneBlock n))

theorem stickF_injective : Function.Injective (stickF n) :=
  ((rename_injective _ (oneBlock n).symm.injective).comp stick_injective).comp
    (rename_injective _ (oneBlock n).injective)

theorem evR_stickF (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) :
    evR (stickF n f) x = eval (fun i => (x i : ℂ) * ∏ j with j < i, (1 - (x j : ℂ))) f := by
  simp only [evR, stickF, AlgHom.comp_apply, eval_rename, eval_stick]
  rfl

/-- The exponents `b_i = 1 + Σ_{j>i} a_j`. -/
def stickB (a : Fin n → ℝ) (i : Fin n) : ℝ := 1 + ∑ j with i < j, a j

theorem stickB_pos {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (i : Fin n) : 0 < stickB a i :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (ha j).le)

theorem prod_betaR_stick (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    ∏ i, betaR (a i) (stickB a i) = (∏ i, Real.Gamma (a i)) / Real.Gamma (1 + ∑ i, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : stickB a 0 = 1 + ∑ i : Fin n, a i.succ := by
      rw [stickB, Finset.sum_filter, Fin.sum_univ_succ]; simp
    have h1 : ∀ j : Fin n, stickB a j.succ = stickB (fun i => a i.succ) j := by
      intro j
      rw [stickB, stickB, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]
    rw [Fin.prod_univ_succ, h0]
    simp only [h1]
    rw [ih (fun i => a i.succ) fun i => ha _, Fin.prod_univ_succ, Fin.sum_univ_succ, betaR]
    have h2 : 0 < Real.Gamma (1 + ∑ i : Fin n, a i.succ) := Real.Gamma_pos_of_pos
      (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (ha _).le))
    rw [show a 0 + (1 + ∑ i : Fin n, a i.succ) = 1 + (a 0 + ∑ i : Fin n, a i.succ) by ring]
    field_simp

/-- The integral of a monomial in the stick-breaking coordinates. -/
theorem integral_stickF_monomial {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (β : Fin n →₀ ℕ) (c : ℂ) :
    ∫ x, evR (stickF n (monomial β c)) x * jacobiWeight a (stickB a) x =
      c * (((∏ i, rising (a i) (β i) * Real.Gamma (a i)) /
        Real.Gamma (1 + ∑ i, a i + ∑ i, (β i : ℝ)) : ℝ) : ℂ) := by
  have h1 : ∀ x : Fin n → ℝ, evR (stickF n (monomial β c)) x * jacobiWeight a (stickB a) x =
      c * jacobiWeight (fun i => a i + β i) (stickB fun i => a i + β i) x := by
    intro x
    have e : (stickB fun i => a i + (β i : ℝ)) =
        fun i => stickB a i + ((∑ j with i < j, β j : ℕ) : ℝ) := by
      funext i
      simp only [stickB, Finset.sum_add_distrib]
      push_cast; ring
    rw [e, ← mul_jacobiWeight a (stickB a) β (fun i => ∑ j with i < j, β j), ← mul_assoc]
    congr 1
    rw [evR_stickF, eval_monomial]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_comm' (by simp)
  simp only [h1]
  have hα : ∀ i, 0 < a i + (β i : ℝ) := fun i =>
    add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  rw [integral_const_mul, integral_jacobiWeight hα (stickB_pos hα), prod_betaR_stick n _ hα]
  simp only [Finset.sum_add_distrib, fun i => Gamma_add_eq_rising (ha i) (β i), add_assoc]

/-- For homogeneous `p` of degree `e`, `∫ p(τ(x)) w(x) dx = (∏ Γ(a_i)/Γ(1+|a|+e)) L_a(p)`. -/
theorem integral_stickF {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {p : MvPolynomial (Fin n) ℂ} {e : ℕ}
    (hp : p.IsHomogeneous e) :
    ∫ x, evR (stickF n p) x * jacobiWeight a (stickB a) x =
      (((∏ i, Real.Gamma (a i)) / Real.Gamma (1 + ∑ i, a i + e) : ℝ) : ℂ) *
        gammaL (fun i => (a i : ℂ)) p := by
  have hi := jacobi_weightIntegrable ha (stickB_pos ha)
  have h1 : ∀ x : Fin n → ℝ, evR (stickF n p) x * jacobiWeight a (stickB a) x =
      ∑ β ∈ p.support, evR (stickF n (monomial β (AddMonoidAlgebra.coeff p β))) x *
        jacobiWeight a (stickB a) x := by
    intro x
    rw [← Finset.sum_mul]
    congr 1
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, evR]
  simp only [h1]
  rw [integral_finsetSum _ fun β _ => hi.poly _]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [integral_stickF_monomial ha, gammaL_monomial]
  have h2 : ∑ i, (β i : ℝ) = e := by
    have h := hp.degree_eq_sum_deg_support hβ
    have h' : ∑ i ∈ β.support, β i = ∑ i, β i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi
    rw [h, h']; push_cast; rfl
  have h3 : ∀ i, ((rising (a i) (β i) : ℝ) : ℂ) = rising (a i : ℂ) (β i) := fun i =>
    rising_map Complex.ofRealHom (a i) (β i)
  rw [h2, Finset.prod_mul_distrib]
  simp only [← h3]
  push_cast
  ring

/-- **`cor:dirichlet`.** -/
theorem corollary_dirichlet {a : Fin n → ℚ} (ha : ∀ i, 0 < a i)
    (hint : ∀ i j, (¬ ∃ k : ℕ, a i = k) → (¬ ∃ k : ℕ, a j = k) → i = j)
    {f : MvPolynomial (Fin n) ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    {m : ℕ | gammaL (fun i => (a i : ℂ)) (f ^ m) ≠ 0}.Infinite := by
  classical
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have ha' : ∀ i, (0 : ℝ) < a i := fun i => by exact_mod_cast ha i
  let b : Fin n → ℚ := fun i => 1 + ∑ j with i < j, a j
  have hb : (fun i => (b i : ℝ)) = stickB fun i => (a i : ℝ) := by
    funext i; simp only [b, stickB]; push_cast; rfl
  have hb0 : ∀ i, 0 < b i := fun i =>
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (ha j).le)
  have hab : ∀ i, (∃ k : ℕ, a i = k) ∨ ∃ k : ℕ, b i = k := by
    intro i
    by_cases hi : ∃ k : ℕ, a i = k
    · exact .inl hi
    · have h1 : ∀ j, i < j → ∃ k : ℕ, a j = k := fun j hj => by
        by_contra h; exact hj.ne (hint i j hi h)
      choose! k hk using h1
      refine .inr ⟨1 + ∑ j with i < j, k j, ?_⟩
      simp only [b]
      push_cast
      congr 1
      exact Finset.sum_congr rfl fun j hj => hk j (Finset.mem_filter.1 hj).2
  have hw := jacobi_weightIntegrable ha' (b := fun i => (b i : ℝ)) fun i => by exact_mod_cast hb0 i
  have hC := corollary_jacobi ha hb0 hab hw
  have h1 := hC.eq_zero (stickF n f) ⟨N + 1, fun m hm => by
    have h2 := integral_stickF ha' (hf.pow m)
    have h3 : gammaL (fun i => (((a i : ℚ) : ℝ) : ℂ)) (f ^ m) = 0 := by
      by_contra h
      have := hN (show m ∈ {m : ℕ | gammaL (fun i => (a i : ℂ)) (f ^ m) ≠ 0} by
        simpa using h)
      omega
    rw [h3, mul_zero, ← hb] at h2
    simpa only [evR, map_pow] using h2⟩
  exact hf0 ((map_eq_zero_iff _ stickF_injective).1 h1)

end SemialgMoments

end
