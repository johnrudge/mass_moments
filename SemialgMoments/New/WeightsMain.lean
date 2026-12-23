module

public import SemialgMoments.New.WeightsGeneric
public import SemialgMoments.New.WeightsGamma
public import SemialgMoments.New.WeightsExample

/-!
# Weights: the final statements (paper, §9)

Definitions needed to read the statements are in `New/WeightsDefs` (`WeightIntegrable`,
`weightMoment`, `weightKernel`, `WeightConclusions`, `jacobiWeight`, `rising`, `jacobiHat`, `jacobiX`,
`JacobiStatement`, `gammaL`, `gammaY`), `New/WeightsExample` (`weightLinForm c = Σ c_i x_i`) and, as for
`Main`, in `Defs`, `PolyDefs`, `PairThms` (`limsupRoot`) and `Polytope` (`IsMathieuSubspace`).
-/

open MeasureTheory Set MvPolynomial Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments.WeightsMain

variable {n : ℕ}

/-! ## Algebraic normalised moments -/

/-- **Theorem 9.1** (`thm:weights`). The conclusions are listed in `WeightConclusions`. -/
theorem thm_9_1 (h : (Fin n → ℝ) → ℂ) (hh : SemialgFun h) (hint : WeightIntegrable h)
    (hM : ¬ piP (∫ x, h x))
    (hnormal : ∀ β : Fin n →₀ ℕ,
      (∫ x, (∏ i, (x i : ℂ) ^ β i) * h x) / (∫ x, h x) ∈ KZ.Qbar) :
    WeightConclusions h hint :=
  theorem_weights hh hint hM hnormal

/-- The remark after Theorem 9.1: `M ∉ π𝒫` if `M` is a non-zero algebraic number. -/
theorem thm_9_1_remark {M : ℂ} (hM : M ∈ KZ.Qbar) (h0 : M ≠ 0) : ¬ piP M :=
  fun h => h0 (eq_zero_of_piP hM h)

/-- (eq:beta), with the integrability of the Jacobi weights against polynomials. -/
theorem eq_beta {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    WeightIntegrable (jacobiWeight a b) ∧ (∫ x, jacobiWeight a b x) ≠ 0 ∧
    ∀ k : Fin n →₀ ℕ, (∫ x, (∏ i, (x i : ℂ) ^ k i) * jacobiWeight a b x) /
      (∫ x, jacobiWeight a b x) = ((∏ i, rising (a i) (k i) / rising (a i + b i) (k i) : ℝ) : ℂ) := by
  have hM : (∫ x, jacobiWeight a b x) ≠ 0 := by
    rw [integral_jacobiWeight ha hb]
    exact_mod_cast (Finset.prod_pos fun i _ => betaR_pos (ha i) (hb i)).ne'
  exact ⟨jacobi_weightIntegrable ha hb, hM, fun k => by
    rw [jacobi_moment ha hb, mul_div_cancel_left₀ _ hM]⟩

/-- **Corollary 9.2** (`cor:jacobi`). -/
theorem cor_9_2 {a b : Fin n → ℚ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hab : ∀ i, (∃ k : ℕ, a i = k) ∨ ∃ k : ℕ, b i = k) :
    ∃ hint : WeightIntegrable (jacobiWeight (fun i => (a i : ℝ)) (fun i => (b i : ℝ))),
      WeightConclusions (jacobiWeight (fun i => (a i : ℝ)) (fun i => (b i : ℝ))) hint :=
  have hint := jacobi_weightIntegrable (fun i => by exact_mod_cast ha i)
    fun i => by exact_mod_cast hb i
  ⟨hint, corollary_jacobi ha hb hab hint⟩

/-- **Corollary 9.3** (`cor:dirichlet`). At most one `a_i` is not an integer. -/
theorem cor_9_3 {a : Fin n → ℚ} (ha : ∀ i, 0 < a i)
    (hint : ∀ i j, (¬ ∃ k : ℕ, a i = k) → (¬ ∃ k : ℕ, a j = k) → i = j)
    {f : MvPolynomial (Fin n) ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    {m : ℕ | gammaL (fun i => (a i : ℂ)) (f ^ m) ≠ 0}.Infinite :=
  corollary_dirichlet ha hint hf hf0

/-! ## Generic exponents -/

/-- (eq:hatM): `jacobiHat` is `∏ (a_i+b_i)_{md} 𝔼_{a,b}(f^m)` for real `a, b > 0`. -/
theorem eq_hatM {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {d : ℕ}
    {f : MvPolynomial (Fin n) ℂ} (hf : ∀ i, f.degreeOf i ≤ d) (m : ℕ) :
    jacobiHat (m * d) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (f ^ m) =
      ((∏ i, rising (a i + b i) (m * d) : ℝ) : ℂ) *
        ((∫ x, evR f x ^ m * jacobiWeight a b x) / ∫ x, jacobiWeight a b x) := by
  rw [jacobiHat_eq ha hb (degreeOf_pow_le' hf m)]
  simp only [evR, map_pow]

/-- **Lemma 9.5** (`lem:Xd`). -/
theorem lem_9_5 (n d : ℕ) :
    -- `X_d` is Zariski closed, defined by (finitely many) polynomials over `ℚ`
    (∃ T : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ),
      jacobiX n d = {q | ∀ Q ∈ T, aeval (Sum.elim q.1 q.2) Q = 0}) ∧
    -- it is proper
    jacobiX n d ≠ univ ∧
    -- it contains no point as in Corollary 9.2
    ∀ a b : Fin n → ℚ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ i, (∃ k : ℕ, a i = k) ∨ ∃ k : ℕ, b i = k) →
        ((fun i => (a i : ℂ)), fun i => (b i : ℂ)) ∉ jacobiX n d :=
  ⟨jacobiX_closed n d, jacobiX_ne_univ n d, fun _ _ ha hb hab => jacobi_notMem_jacobiX ha hb hab d⟩

/-- **Lemma 9.5**, last assertion. -/
theorem lem_9_5' {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : ∀ d ≥ 1, ((fun i => (a i : ℂ)), fun i => (b i : ℂ)) ∉ jacobiX n d) :
    JacobiStatement a b :=
  jacobiStatement_of_notMem ha hb h

/-- **Theorem 9.4 (i)** (`thm:generic`): the polynomials `Q_j`. -/
theorem thm_9_4_i (n : ℕ) : ∃ Q : ℕ → MvPolynomial (Fin n ⊕ Fin n) ℚ, (∀ j, Q j ≠ 0) ∧
    ∀ a b : Fin n → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ j, aeval (Sum.elim a b) (Q j) ≠ 0) → JacobiStatement a b :=
  generic_i n

/-- **Theorem 9.4 (i)**: almost all exponents. -/
theorem thm_9_4_i_ae (n : ℕ) : ∀ᵐ p : (Fin n → ℝ) × (Fin n → ℝ),
    (∀ i, 0 < p.1 i) → (∀ i, 0 < p.2 i) → JacobiStatement p.1 p.2 :=
  generic_i_ae n

/-- **Theorem 9.4 (i)**: algebraically independent exponents. -/
theorem thm_9_4_i_algInd {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : AlgebraicIndependent ℚ (Sum.elim a b)) : JacobiStatement a b :=
  generic_i_algInd ha hb h

/-- **Theorem 9.4 (ii)**. -/
theorem thm_9_4_ii (n : ℕ) {l : ℝ} (hl0 : 0 < l) (hl : Transcendental ℚ l) :
    JacobiStatement (fun _ : Fin n => l) fun _ => l :=
  generic_ii n hl0 hl

/-- The remark after Theorem 9.4: `V_{a,b}` is a Mathieu subspace for these exponents. -/
theorem thm_9_4_mathieu {a b : Fin n → ℝ} (h : JacobiStatement a b)
    (hint : WeightIntegrable (jacobiWeight a b)) : IsMathieuSubspace (weightKernel _ hint) :=
  h.mathieu hint

/-- The remark after the proof of Theorem 9.4, on curves `λ ↦ (α(λ), β(λ))` given by polynomials
over `ℚ`. One point of Corollary 9.2 on the curve suffices. -/
theorem curve_9 (α β : Fin n → Polynomial ℚ) {a₀ b₀ : Fin n → ℚ} (ha₀ : ∀ i, 0 < a₀ i)
    (hb₀ : ∀ i, 0 < b₀ i) (hab : ∀ i, (∃ k : ℕ, a₀ i = k) ∨ ∃ k : ℕ, b₀ i = k) (t : ℂ)
    (hα : ∀ i, Polynomial.aeval t (α i) = (a₀ i : ℂ))
    (hβ : ∀ i, Polynomial.aeval t (β i) = (b₀ i : ℂ)) {l : ℝ} (hl : Transcendental ℚ l)
    (ha : ∀ i, 0 < Polynomial.aeval l (α i)) (hb : ∀ i, 0 < Polynomial.aeval l (β i)) :
    JacobiStatement (fun i => Polynomial.aeval l (α i)) fun i => Polynomial.aeval l (β i) :=
  generic_curve α β ha₀ hb₀ hab t hα hβ hl ha hb

/-- The sentence after the proof of Theorem 9.4: finite determination with `N = N(n,d)`
independent of the exponents. (`𝔼_{a,b}(f^m) = 0` is the vanishing of the integral.) -/
theorem finite_9 (n d : ℕ) : ∃ N, ∀ a b : Fin n → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    ∀ f : MvPolynomial (Fin n) ℂ, (∀ i, f.degreeOf i ≤ d) →
      (∀ m, 1 ≤ m → m ≤ N → ∫ x, evR f x ^ m * jacobiWeight a b x = 0) →
        ∀ m ≥ 1, ∫ x, evR f x ^ m * jacobiWeight a b x = 0 :=
  jacobi_finite n d

/-! ## Gamma weights -/

/-- `L_a(x^β) = ∏ (a_i)_{β_i}`. -/
theorem gammaL_apply (a : Fin n → ℂ) (β : Fin n →₀ ℕ) :
    gammaL a (monomial β 1) = ∏ i, rising (a i) (β i) := by
  rw [gammaL_monomial, one_mul]

/-- **Theorem 9.7** (`thm:gamma`): the sets `W_d`. -/
theorem thm_9_7 (n d : ℕ) :
    (∃ T : Finset (MvPolynomial (Fin n) ℚ), gammaY n d = {a | ∀ Q ∈ T, aeval a Q = 0}) ∧
    gammaY n d ≠ univ ∧
    ∀ a : Fin n → ℚ, (∀ i, 0 < a i) →
      (∀ i j, (¬ ∃ k : ℕ, a i = k) → (¬ ∃ k : ℕ, a j = k) → i = j) →
        (fun i => (a i : ℂ)) ∉ gammaY n d :=
  ⟨gammaY_closed n d, gammaY_ne_univ n d, fun _ ha hint => dirichlet_notMem_gammaY ha hint d⟩

/-- **Theorem 9.7**: outside `⋃ W_d`, `L_a(f^m) ≠ 0` for infinitely many `m`. -/
theorem thm_9_7' {a : Fin n → ℂ} (ha : a ∉ ⋃ d ≥ 1, gammaY n d) {f : MvPolynomial (Fin n) ℂ}
    {d : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    {m : ℕ | gammaL a (f ^ m) ≠ 0}.Infinite :=
  gamma_infinite (fun d hd h => ha (mem_iUnion₂.2 ⟨d, hd, h⟩)) hf hf0

/-- **Theorem 9.7**: `a = (λ,…,λ)` with `λ ∈ ℂ` transcendental. -/
theorem thm_9_7_const {l : ℂ} (hl : Transcendental ℚ l) {f : MvPolynomial (Fin n) ℂ}
    {d : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    {m : ℕ | gammaL (fun _ : Fin n => l) (f ^ m) ≠ 0}.Infinite :=
  gamma_infinite (fun d _ => const_notMem_gammaY hl d) hf hf0

/-- **Example 9.8** (`ex:Y1`): the generating function, for `|c_i t| < 1` and principal powers. -/
theorem ex_9_8_series (a c : Fin n → ℂ) (t : ℂ) (h : ∀ i, ‖c i * t‖ < 1) :
    HasSum (fun m : ℕ => gammaL a (weightLinForm c ^ m) * (t ^ m / (m.factorial : ℂ)))
      (∏ i, (1 - c i * t) ^ (-a i)) :=
  gammaL_linForm_hasSum a c t h

/-- **Example 9.8**: `Y₁` is a union of hyperplanes, without points in `ℝ_{>0}ⁿ`. -/
theorem ex_9_8 (n : ℕ) :
    gammaY n 1 = {a | ∃ I : Finset (Fin n), I.Nonempty ∧ ∑ i ∈ I, a i = 0} ∧
    ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → (fun i => (a i : ℂ)) ∉ gammaY n 1 :=
  ⟨gammaY_one n, fun _ ha => pos_notMem_gammaY_one ha⟩

end SemialgMoments.WeightsMain

end
