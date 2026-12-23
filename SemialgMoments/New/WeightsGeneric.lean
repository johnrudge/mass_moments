module

public import SemialgMoments.New.WeightsElim
public import SemialgMoments.New.WeightsJacobi
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Jacobi weights with generic exponents (paper, `lem:Xd`, `thm:generic`)
-/

open MeasureTheory Set MvPolynomial Problem26
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {n : ℕ}

/-- The exponents `β` with `β_i ≤ d` for all `i`. -/
def boxExp (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ => d)

theorem mem_boxExp {d : ℕ} {β : Fin n →₀ ℕ} : β ∈ boxExp n d ↔ ∀ i, β i ≤ d := by
  simp [boxExp, Finsupp.le_def]

theorem support_subset_boxExp {d : ℕ} {f : MvPolynomial (Fin n) ℂ} :
    f.support ⊆ boxExp n d ↔ ∀ i, f.degreeOf i ≤ d := by
  simp only [degreeOf_le_iff, Finset.subset_iff, mem_boxExp]
  exact ⟨fun h i β hβ => h hβ i, fun h β hβ i => h i β hβ⟩

theorem degreeOf_pow_le' {d : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : ∀ i, f.degreeOf i ≤ d) (m : ℕ)
    (i : Fin n) : (f ^ m).degreeOf i ≤ m * d :=
  (degreeOf_pow_le i f m).trans (Nat.mul_le_mul_left m (hf i))

/-- The functional `jacobiHat` with the exponents as unknowns. -/
def jacobiU (n d m : ℕ) (β : Fin n →₀ ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  ∏ i, rising (X (Sum.inl i)) (β i) *
    rising (X (Sum.inl i) + X (Sum.inr i) + (β i : MvPolynomial (Fin n ⊕ Fin n) ℚ)) (m * d - β i)

theorem aeval_jacobiU (d m : ℕ) (β : Fin n →₀ ℕ) (θ : Fin n ⊕ Fin n → ℂ) :
    aeval θ (jacobiU n d m β) = ∏ i, rising (θ (Sum.inl i)) (β i) *
      rising (θ (Sum.inl i) + θ (Sum.inr i) + β i) (m * d - β i) := by
  have h : ∀ (q : MvPolynomial (Fin n ⊕ Fin n) ℚ) k, aeval θ (rising q k) = rising (aeval θ q) k :=
    fun q k => rising_map (aeval θ : MvPolynomial (Fin n ⊕ Fin n) ℚ →ₐ[ℚ] ℂ).toRingHom q k
  simp only [jacobiU, map_prod, map_mul, h, map_add, aeval_X, map_natCast]

theorem func_jacobiU (d m : ℕ) (θ : Fin n ⊕ Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    func (fun β => aeval θ (jacobiU n d m β)) p =
      jacobiHat (m * d) (fun i => θ (Sum.inl i)) (fun i => θ (Sum.inr i)) p := by
  simp only [aeval_jacobiU]; rfl

theorem mem_jacobiX_iff (d : ℕ) (q : (Fin n → ℂ) × (Fin n → ℂ)) :
    q ∈ jacobiX n d ↔ Sum.elim q.1 q.2 ∈ {θ : Fin n ⊕ Fin n → ℂ | ∃ f : MvPolynomial (Fin n) ℂ,
      f ≠ 0 ∧ f.support ⊆ boxExp n d ∧
        ∀ m ≥ 1, func (fun β => aeval θ (jacobiU n d m β)) (f ^ m) = 0} := by
  simp only [jacobiX, mem_ofPred_eq, func_jacobiU, support_subset_boxExp, Sum.elim_inl, Sum.elim_inr]

/-- `X_d` is Zariski closed and defined over `ℚ`. -/
theorem jacobiX_closed (n d : ℕ) : ∃ T : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ),
    jacobiX n d = {q | ∀ Q ∈ T, aeval (Sum.elim q.1 q.2) Q = 0} := by
  obtain ⟨T, hT⟩ := exceptional_closed (boxExp n d) (jacobiU n d)
  refine ⟨T, Set.ext fun q => ?_⟩
  rw [mem_jacobiX_iff, hT]; rfl

/-- `M̂ = ∏ (a_i+b_i)_N · 𝔼_{a,b}(p)` for real `a, b > 0` and `p` of partial degree at most `N`. -/
theorem jacobiHat_eq {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {N : ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hp : ∀ i, p.degreeOf i ≤ N) :
    jacobiHat N (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) p =
      ((∏ i, rising (a i + b i) N : ℝ) : ℂ) *
        ((∫ x, evR p x * jacobiWeight a b x) / ∫ x, jacobiWeight a b x) := by
  have hM : (∫ x, jacobiWeight a b x) ≠ 0 := by
    rw [integral_jacobiWeight ha hb]
    exact_mod_cast (Finset.prod_pos fun i _ => betaR_pos (ha i) (hb i)).ne'
  have hc : ∀ (x : ℝ) k, ((rising x k : ℝ) : ℂ) = rising (x : ℂ) k := fun x k =>
    rising_map Complex.ofRealHom x k
  rw [integral_func volume _ (jacobi_weightIntegrable ha hb), func, jacobiHat, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [jacobi_moment ha hb, mul_div_assoc, mul_div_cancel_left₀ _ hM, mul_left_comm,
    ← Complex.ofReal_mul, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := (rising_pos (add_pos (ha i) (hb i)) (k i)).ne'
  have h2 : k i ≤ N := (degreeOf_le_iff.1 (hp i)) k hk
  have h3 : rising (a i + b i) N = rising (a i + b i) (k i) * rising (a i + b i + k i) (N - k i) := by
    rw [← rising_add, Nat.add_sub_cancel' h2]
  rw [h3, show rising (a i + b i) (k i) * rising (a i + b i + k i) (N - k i) *
    (rising (a i) (k i) / rising (a i + b i) (k i)) =
      rising (a i) (k i) * rising (a i + b i + k i) (N - k i) by field_simp]
  rw [Complex.ofReal_mul, hc, hc]
  push_cast; rfl

theorem jacobiHat_eq_zero_iff {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {d : ℕ}
    {f : MvPolynomial (Fin n) ℂ} (hf : ∀ i, f.degreeOf i ≤ d) (m : ℕ) :
    jacobiHat (m * d) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (f ^ m) = 0 ↔
      ∫ x, evR f x ^ m * jacobiWeight a b x = 0 := by
  have hM : (∫ x, jacobiWeight a b x) ≠ 0 := by
    rw [integral_jacobiWeight ha hb]
    exact_mod_cast (Finset.prod_pos fun i _ => betaR_pos (ha i) (hb i)).ne'
  have h1 : ((∏ i, rising (a i + b i) (m * d) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun i _ => rising_pos (add_pos (ha i) (hb i)) _).ne'
  rw [jacobiHat_eq ha hb (degreeOf_pow_le' hf m), mul_eq_zero, or_iff_right h1, div_eq_zero_iff,
    or_iff_left hM]
  simp only [evR, map_pow]

/-- `X_d` contains no point as in `cor:jacobi`. -/
theorem jacobi_notMem_jacobiX {a b : Fin n → ℚ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hab : ∀ i, (∃ k : ℕ, a i = k) ∨ ∃ k : ℕ, b i = k) (d : ℕ) :
    ((fun i => (a i : ℂ)), fun i => (b i : ℂ)) ∉ jacobiX n d := by
  rintro ⟨f, hf0, hf, h⟩
  have ha' : ∀ i, (0 : ℝ) < a i := fun i => by exact_mod_cast ha i
  have hb' : ∀ i, (0 : ℝ) < b i := fun i => by exact_mod_cast hb i
  refine hf0 ((corollary_jacobi ha hb hab (jacobi_weightIntegrable ha' hb')).eq_zero f
    ⟨1, fun m hm => (jacobiHat_eq_zero_iff ha' hb' hf m).1 ?_⟩)
  simpa using h m hm

theorem jacobiX_ne_univ (n d : ℕ) : jacobiX n d ≠ univ := fun h =>
  jacobi_notMem_jacobiX (n := n) (a := fun _ => 1) (b := fun _ => 1) (fun _ => one_pos)
    (fun _ => one_pos) (fun _ => .inl ⟨1, by simp⟩) d (h ▸ mem_univ _)

/-- Outside `⋃ X_d` the statement of `thm:generic` holds. -/
theorem jacobiStatement_of_notMem {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : ∀ d ≥ 1, ((fun i => (a i : ℂ)), fun i => (b i : ℂ)) ∉ jacobiX n d) :
    JacobiStatement a b := by
  rintro f ⟨m₀, h0⟩
  by_contra hf
  set d := (∑ i, f.degreeOf i) + 1
  have hd : ∀ i, f.degreeOf i ≤ d := fun i =>
    (Finset.single_le_sum (f := fun i => f.degreeOf i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_succ _)
  refine h ((m₀ + 1) * d) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    ⟨f ^ (m₀ + 1), pow_ne_zero _ hf, degreeOf_pow_le' hd _, fun m hm => ?_⟩
  refine (jacobiHat_eq_zero_iff ha hb (degreeOf_pow_le' hd (m₀ + 1)) m).2 ?_
  have := h0 ((m₀ + 1) * m) (by nlinarith)
  simpa only [evR, map_pow, pow_mul] using this

theorem aeval_real_complex (Q : MvPolynomial (Fin n ⊕ Fin n) ℚ) (a b : Fin n → ℝ) :
    aeval (Sum.elim (fun i => (a i : ℂ)) fun i => (b i : ℂ)) Q =
      ((aeval (Sum.elim a b) Q : ℝ) : ℂ) := by
  have h := aeval_algebraMap_apply (A := ℝ) ℂ (Sum.elim a b) Q
  refine Eq.trans ?_ h
  congr 2
  funext i; cases i <;> rfl

/-- The polynomials `Q_d`. -/
theorem exists_jacobiQ (n d : ℕ) : ∃ Q : MvPolynomial (Fin n ⊕ Fin n) ℚ, Q ≠ 0 ∧
    ∀ q ∈ jacobiX n d, aeval (Sum.elim q.1 q.2) Q = 0 := by
  obtain ⟨T, hT⟩ := jacobiX_closed n d
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 (jacobiX_ne_univ n d)
  rw [hT] at hq
  simp only [mem_ofPred_eq, not_forall] at hq
  obtain ⟨Q, hQT, hQ⟩ := hq
  exact ⟨Q, fun h => hQ (by rw [h, map_zero]), fun q hq => by rw [hT] at hq; exact hq Q hQT⟩

/-- **`thm:generic` (i)**, the polynomials `Q_j`. -/
theorem generic_i (n : ℕ) : ∃ Q : ℕ → MvPolynomial (Fin n ⊕ Fin n) ℚ, (∀ j, Q j ≠ 0) ∧
    ∀ a b : Fin n → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ j, aeval (Sum.elim a b) (Q j) ≠ 0) → JacobiStatement a b := by
  choose Q hQ0 hQ using exists_jacobiQ n
  refine ⟨Q, hQ0, fun a b ha hb h => jacobiStatement_of_notMem ha hb fun d _ hd => h d ?_⟩
  have := hQ d _ hd
  rw [aeval_real_complex] at this
  exact_mod_cast this

/-- **`thm:generic` (i)**, almost all exponents. -/
theorem generic_i_ae (n : ℕ) : ∀ᵐ p : (Fin n → ℝ) × (Fin n → ℝ),
    (∀ i, 0 < p.1 i) → (∀ i, 0 < p.2 i) → JacobiStatement p.1 p.2 := by
  obtain ⟨Q, hQ0, hQ⟩ := generic_i n
  have h1 : ∀ᵐ x : Fin n ⊕ Fin n → ℝ, ∀ j, aeval x (Q j) ≠ 0 := by
    rw [ae_all_iff]
    exact fun j => Geo.SA.ae_eval₂_ne_zero (algebraMap ℚ ℝ).injective (hQ0 j)
  have h2 := (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Fin n ⊕ Fin n => ℝ)
    |>.quasiMeasurePreserving.ae h1
  filter_upwards [h2] with p hp ha hb
  refine hQ p.1 p.2 ha hb fun j => ?_
  have e : (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n => ℝ).symm p =
      Sum.elim p.1 p.2 := by
    funext i; cases i <;> rfl
  rw [← e]; exact hp j

/-- **`thm:generic` (i)**, algebraically independent exponents. -/
theorem generic_i_algInd {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : AlgebraicIndependent ℚ (Sum.elim a b)) : JacobiStatement a b := by
  obtain ⟨Q, hQ0, hQ⟩ := generic_i n
  exact hQ a b ha hb fun j h0 => hQ0 j (h (h0.trans (map_zero _).symm))

/-- The remark after `thm:generic`: curves `λ ↦ (α(λ), β(λ))` given by polynomials over `ℚ` which
pass through at least one point of `cor:jacobi`. -/
theorem generic_curve (α β : Fin n → Polynomial ℚ) {a₀ b₀ : Fin n → ℚ} (ha₀ : ∀ i, 0 < a₀ i)
    (hb₀ : ∀ i, 0 < b₀ i) (hab : ∀ i, (∃ k : ℕ, a₀ i = k) ∨ ∃ k : ℕ, b₀ i = k) (t : ℂ)
    (hα : ∀ i, Polynomial.aeval t (α i) = (a₀ i : ℂ))
    (hβ : ∀ i, Polynomial.aeval t (β i) = (b₀ i : ℂ)) {l : ℝ} (hl : Transcendental ℚ l)
    (ha : ∀ i, 0 < Polynomial.aeval l (α i)) (hb : ∀ i, 0 < Polynomial.aeval l (β i)) :
    JacobiStatement (fun i => Polynomial.aeval l (α i)) fun i => Polynomial.aeval l (β i) := by
  refine jacobiStatement_of_notMem ha hb fun d _ hd => ?_
  obtain ⟨T, hT⟩ := jacobiX_closed n d
  have h1 := jacobi_notMem_jacobiX ha₀ hb₀ hab d
  rw [hT] at h1 hd
  simp only [mem_ofPred_eq, not_forall] at h1
  obtain ⟨Q, hQT, hQ⟩ := h1
  have h2 := hd Q hQT
  rw [aeval_real_complex] at h2
  have h3 : aeval (Sum.elim (fun i => Polynomial.aeval l (α i))
      fun i => Polynomial.aeval l (β i)) Q = 0 := by exact_mod_cast h2
  let q : Polynomial ℚ := aeval (Sum.elim α β) Q
  have h4 : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (s : A), Polynomial.aeval s q =
      aeval (Sum.elim (fun i => Polynomial.aeval s (α i)) fun i => Polynomial.aeval s (β i)) Q := by
    intro A _ _ s
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext i; cases i <;> rfl
  have h5 : q ≠ 0 := fun h => hQ (by
    have := h4 t
    rw [h, map_zero] at this
    simp only [hα, hβ] at this
    exact this.symm)
  exact hl ⟨q, h5, (h4 l).trans h3⟩

/-- **`thm:generic` (ii).** -/
theorem generic_ii (n : ℕ) {l : ℝ} (hl0 : 0 < l) (hl : Transcendental ℚ l) :
    JacobiStatement (fun _ : Fin n => l) fun _ => l := by
  have := generic_curve (n := n) (fun _ => Polynomial.X) (fun _ => Polynomial.X) (a₀ := fun _ => 1)
    (b₀ := fun _ => 1) (fun _ => one_pos) (fun _ => one_pos) (fun _ => .inl ⟨1, by simp⟩) 1
    (by simp) (by simp) hl (by simpa using fun _ => hl0) (by simpa using fun _ => hl0)
  simpa only [Polynomial.aeval_X] using this

/-- The number of moments needed is independent of the exponents. -/
theorem jacobi_finite (n d : ℕ) : ∃ N, ∀ a b : Fin n → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    ∀ f : MvPolynomial (Fin n) ℂ, (∀ i, f.degreeOf i ≤ d) →
      (∀ m, 1 ≤ m → m ≤ N → ∫ x, evR f x ^ m * jacobiWeight a b x = 0) →
        ∀ m ≥ 1, ∫ x, evR f x ^ m * jacobiWeight a b x = 0 := by
  obtain ⟨N, hN⟩ := exceptional_finite (boxExp n d) (jacobiU n d)
  refine ⟨N, fun a b ha hb f hf h m hm => ?_⟩
  have := hN (Sum.elim (fun i => (a i : ℂ)) fun i => (b i : ℂ)) f (support_subset_boxExp.2 hf)
    (fun m h1 h2 => by
      rw [func_jacobiU]; exact (jacobiHat_eq_zero_iff ha hb hf m).2 (h m h1 h2)) m hm
  rw [func_jacobiU] at this
  exact (jacobiHat_eq_zero_iff ha hb hf m).1 this

/-- The statement of `thm:generic` implies that `V_{a,b}` is a Mathieu subspace. -/
theorem JacobiStatement.mathieu {a b : Fin n → ℝ} (h : JacobiStatement a b)
    (hi : WeightIntegrable (jacobiWeight a b)) : IsMathieuSubspace (weightKernel _ hi) :=
  fun f hf g => ⟨1, fun m hm => by
    have : f = 0 := h f ⟨1, fun m hm => by
      have : ∫ x, evR (f ^ m) x * jacobiWeight a b x = 0 := hf m hm
      simpa only [evR, map_pow] using this⟩
    rw [this, zero_pow (by omega), mul_zero]
    exact Submodule.zero_mem _⟩

end SemialgMoments

end
