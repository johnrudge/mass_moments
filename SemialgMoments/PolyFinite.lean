module

public import SemialgMoments.PolyThms
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finitely many moments suffice (paper, Proposition 7.3)

For `f = Σ_{i<k} c_i x^{a_i}`, the moment `∫ f^m` times a product of non-zero denominators is the
value at `(a, c)` of a polynomial `finPoly n k m`, and Hilbert's basis theorem applies.
-/

open MeasureTheory Set MvPolynomial Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The unknowns: exponents `a_{ij}` and coefficients `c_i`. -/
abbrev FinVar (n k : ℕ) := (Fin k × Fin n) ⊕ Fin k

/-- The denominator `∏_j (1 + Σ_l a_{φ l, j})` of `∫ ∏_l x^{a_{φ l}}`. -/
def finDen {n k m : ℕ} (φ : Fin m → Fin k) : MvPolynomial (FinVar n k) ℂ :=
  ∏ j : Fin n, (∑ l, X (Sum.inl (φ l, j)) + 1)

/-- The `m`-th moment times all denominators, as a polynomial in `(a, c)`. -/
def finPoly (n k m : ℕ) : MvPolynomial (FinVar n k) ℂ :=
  ∑ φ : Fin m → Fin k, (∏ l, X (Sum.inr (φ l))) * ∏ ψ ∈ Finset.univ.erase φ, finDen ψ

/-- The point `(a, c)`. -/
def finPt {n k : ℕ} (a : Fin k → Fin n →₀ ℕ) (c : Fin k → ℂ) : FinVar n k → ℂ :=
  Sum.elim (fun p => (a p.1 p.2 : ℂ)) c

theorem eval_finDen {n k m : ℕ} (a : Fin k → Fin n →₀ ℕ) (c : Fin k → ℂ) (φ : Fin m → Fin k) :
    eval (finPt a c) (finDen φ) = ∏ j, (((∑ l, a (φ l)) j : ℂ) + 1) := by
  simp only [finDen, map_prod, map_add, map_sum, eval_X, map_one, finPt, Sum.elim_inl,
    Finsupp.coe_finsetSum, Finset.sum_apply, Nat.cast_sum]

theorem eval_finDen_ne_zero {n k m : ℕ} (a : Fin k → Fin n →₀ ℕ) (c : Fin k → ℂ)
    (φ : Fin m → Fin k) : eval (finPt a c) (finDen φ) ≠ 0 := by
  rw [eval_finDen]
  exact Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_add_one_ne_zero _

theorem cubeIntC_monomial {n : ℕ} (s : Fin n →₀ ℕ) (c : ℂ) :
    Qbar.cubeIntC (monomial s c) = c / ∏ i, ((s i : ℂ) + 1) := by
  rw [Qbar.cubeIntC_eq_sum_of_subset _ (T := {s}) support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, ite_eq_left rfl]

theorem integral_pow_eq {n k : ℕ} (a : Fin k → Fin n →₀ ℕ) (c : Fin k → ℂ) (m : ℕ) :
    ∫ x in Icc (0 : Fin n → ℝ) 1, evR (∑ i, monomial (a i) (c i)) x ^ m =
      ∑ φ : Fin m → Fin k, (∏ l, c (φ l)) / eval (finPt a c) (finDen φ) := by
  have h1 : ∀ x : Fin n → ℝ, evR (∑ i, monomial (a i) (c i)) x ^ m =
      ∑ φ : Fin m → Fin k, evR (monomial (∑ l, a (φ l)) (∏ l, c (φ l))) x := by
    intro x
    simp only [evR, ← map_pow, ← map_sum]
    congr 1
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [monomial_sum_prod]
  simp_rw [h1]
  rw [integral_finsetSum _ fun φ _ => integrableOn_evR _]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [integral_evR, cubeIntC_monomial, eval_finDen]

theorem eval_finPoly {n k : ℕ} (a : Fin k → Fin n →₀ ℕ) (c : Fin k → ℂ) (m : ℕ) :
    eval (finPt a c) (finPoly n k m) = (∏ φ : Fin m → Fin k, eval (finPt a c) (finDen φ)) *
      ∫ x in Icc (0 : Fin n → ℝ) 1, evR (∑ i, monomial (a i) (c i)) x ^ m := by
  rw [integral_pow_eq, Finset.mul_sum, finPoly, map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [map_mul, map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ φ)]
  have := eval_finDen_ne_zero a c φ
  simp only [eval_X, finPt, Sum.elim_inr]
  simp only [finPt] at this
  field_simp

/-- A polynomial with at most `k` monomials is `Σ_{i<k} c_i x^{a_i}`. -/
theorem exists_sum_monomial {n k : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f.support.card ≤ k) :
    ∃ (a : Fin k → Fin n →₀ ℕ) (c : Fin k → ℂ), f = ∑ i, monomial (a i) (c i) := by
  classical
  let e := f.support.equivFin
  refine ⟨fun i => if h : (i : ℕ) < f.support.card then (e.symm ⟨i, h⟩ : Fin n →₀ ℕ) else 0,
    fun i => if h : (i : ℕ) < f.support.card then f.coeff (e.symm ⟨i, h⟩) else 0, ?_⟩
  let F : ℕ → MvPolynomial (Fin n) ℂ := fun i =>
    if h : i < f.support.card then monomial (e.symm ⟨i, h⟩ : Fin n →₀ ℕ) (f.coeff (e.symm ⟨i, h⟩))
    else 0
  have h1 : ∀ i : Fin k, monomial
      (if h : (i : ℕ) < f.support.card then (e.symm ⟨i, h⟩ : Fin n →₀ ℕ) else 0)
      (if h : (i : ℕ) < f.support.card then f.coeff (e.symm ⟨i, h⟩) else 0) = F i := by
    intro i
    by_cases h : (i : ℕ) < f.support.card <;> simp [F, h]
  simp_rw [h1]
  rw [← Finset.sum_range F, ← Finset.sum_subset (Finset.range_mono hf) fun i _ hi => by
    simp only [F]; rw [dite_eq_right]; simpa using hi]
  rw [Finset.sum_range F]
  simp only [F, Fin.is_lt, dite_true, Fin.eta]
  rw [e.symm.sum_comp fun s : f.support => monomial (s : Fin n →₀ ℕ) (f.coeff s),
    Finset.sum_coe_sort f.support fun s => monomial s (f.coeff s)]
  exact f.as_sum

/-- **Proposition 7.3.** For all `n, k, b` there is `N` such that every non-zero `f` in `n`
variables with at most `k` monomials, of any degree, has a non-zero moment `∫ f^m`,
`b ≤ m ≤ N`. -/
theorem proposition_finite (n k b : ℕ) :
    ∃ N, ∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → f.support.card ≤ k →
      ∃ m, b ≤ m ∧ m ≤ N ∧ ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m ≠ 0 := by
  let J : ℕ →o Ideal (MvPolynomial (FinVar n k) ℂ) :=
    ⟨fun N => Ideal.span (finPoly n k '' Icc b N), fun N N' h =>
      Ideal.span_mono (image_mono (Icc_subset_Icc_right h))⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2
    (inferInstance : IsNoetherianRing (MvPolynomial (FinVar n k) ℂ)) J
  refine ⟨N, fun f hf hk => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨a, c, rfl⟩ := exists_sum_monomial hk
  have h1 : J N ≤ RingHom.ker (eval (finPt a c)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    change eval (finPt a c) (finPoly n k m) = 0
    rw [eval_finPoly, hcon m hm.1 hm.2, mul_zero]
  have h2 : ∀ m ≥ b, ∫ x in Icc (0 : Fin n → ℝ) 1, evR (∑ i, monomial (a i) (c i)) x ^ m = 0 := by
    intro m hm
    have h3 : finPoly n k m ∈ J N := by
      rw [hN (max N m) (le_max_left _ _)]
      exact Ideal.subset_span ⟨m, ⟨hm, le_max_right _ _⟩, rfl⟩
    have h4 : eval (finPt a c) (finPoly n k m) = 0 := h1 h3
    rw [eval_finPoly] at h4
    exact (mul_eq_zero.1 h4).resolve_left
      (Finset.prod_ne_zero_iff.2 fun φ _ => eval_finDen_ne_zero a c φ)
  have h5 := (corollary_cube hf 1 ⟨b, fun m hm => by simpa [evR] using h2 m hm⟩).2
  rw [integral_evR, ← C_1, Qbar.cubeIntC_C] at h5
  exact one_ne_zero h5

end SemialgMoments

end
