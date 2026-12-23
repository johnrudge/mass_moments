module

public import SemialgMoments.New.WeightsNormal
public import SemialgMoments.New.BinomBeta
public import SemialgMoments.New.ArithVarRpow
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Jacobi weights (paper, `cor:jacobi`)

`∏ x_i^{a_i-1} (1-x_i)^{b_i-1}` on the open cube: integrals of monomials, semialgebraicity for
rational exponents, and `cor:jacobi`.
-/

open MeasureTheory Set Problem26
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ### Rising factorials -/

theorem rising_zero {R : Type*} [CommRing R] (a : R) : rising a 0 = 1 := by simp [rising]

theorem rising_succ {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    rising a (k + 1) = rising a k * (a + k) := ascPochhammer_succ_eval k a

theorem rising_add {R : Type*} [CommRing R] (a : R) (k l : ℕ) :
    rising a (k + l) = rising a k * rising (a + k) l := by
  induction l with
  | zero => simp [rising_zero]
  | succ l ih => rw [← add_assoc, rising_succ, ih, rising_succ]; push_cast; ring

theorem rising_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) (k : ℕ) :
    φ (rising a k) = rising (φ a) k := by
  induction k with
  | zero => simp [rising_zero]
  | succ k ih => rw [rising_succ, rising_succ, map_mul, ih, map_add, map_natCast]

theorem rising_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < rising a k := ascPochhammer_pos k a ha

/-- `Γ(a+k) = (a)_k Γ(a)`. -/
theorem Gamma_add_eq_rising {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + k) = rising a k * Real.Gamma a := by
  induction k with
  | zero => simp [rising_zero]
  | succ k ih =>
    have h : a + k ≠ 0 := by positivity
    rw [rising_succ, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one h, ih]; ring

/-! ### Integrals -/

/-- `B(a,b) = Γ(a)Γ(b)/Γ(a+b)`. -/
def betaR (a b : ℝ) : ℝ := Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)

theorem betaR_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < betaR a b :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb))

/-- `B(a+k,b) = B(a,b) (a)_k/(a+b)_k`. -/
theorem betaR_add_nat {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    betaR (a + k) b = betaR a b * (rising a k / rising (a + b) k) := by
  have h1 := (rising_pos (add_pos ha hb) k).ne'
  have h2 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  rw [betaR, betaR, Gamma_add_eq_rising ha, show a + k + b = a + b + k by ring,
    Gamma_add_eq_rising (add_pos ha hb)]
  field_simp

variable {n : ℕ}

theorem jacobiWeight_eq_prod (a b : Fin n → ℝ) (x : Fin n → ℝ) :
    jacobiWeight a b x = ∏ i, (Ioo (0 : ℝ) 1).indicator (fun t => ((rBeta (a i) (b i) t : ℝ) : ℂ))
      (x i) := by
  by_cases hx : x ∈ univ.pi fun _ : Fin n => Ioo (0 : ℝ) 1
  · rw [jacobiWeight, indicator_of_mem hx, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [indicator_of_mem (hx i (mem_univ i)), rBeta]
  · rw [jacobiWeight, indicator_of_notMem hx]
    simp only [mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

theorem jacobiWeight_integrable {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Integrable (jacobiWeight a b) := by
  have h1 : jacobiWeight a b = fun x => ∏ i, (Ioo (0 : ℝ) 1).indicator
      (fun t => ((rBeta (a i) (b i) t : ℝ) : ℂ)) (x i) := funext (jacobiWeight_eq_prod a b)
  rw [h1]
  exact Integrable.fintype_prod fun i =>
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_rBeta (ha i) (hb i)).ofReal

theorem integral_jacobiWeight {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∫ x, jacobiWeight a b x = ((∏ i, betaR (a i) (b i) : ℝ) : ℂ) := by
  simp only [jacobiWeight_eq_prod]
  rw [integral_fintype_prod_volume_eq_prod fun i => (Ioo (0 : ℝ) 1).indicator
      (fun t => ((rBeta (a i) (b i) t : ℝ) : ℂ)), Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioo, integral_complex_ofReal, integral_rBeta (ha i) (hb i)]
  rfl

/-- Multiplication by `∏ x_i^{α_i} (1-x_i)^{γ_i}` shifts the exponents. -/
theorem mul_jacobiWeight (a b : Fin n → ℝ) (α γ : Fin n → ℕ) (x : Fin n → ℝ) :
    (∏ i, (x i : ℂ) ^ α i * (1 - (x i : ℂ)) ^ γ i) * jacobiWeight a b x =
      jacobiWeight (fun i => a i + α i) (fun i => b i + γ i) x := by
  by_cases hx : x ∈ univ.pi fun _ : Fin n => Ioo (0 : ℝ) 1
  · rw [jacobiWeight, jacobiWeight, indicator_of_mem hx, indicator_of_mem hx, Complex.ofReal_prod,
      Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨h0, h1⟩ := hx i (mem_univ i)
    have h2 : 0 < 1 - x i := by linarith
    rw [show a i + α i - 1 = a i - 1 + α i by ring, show b i + γ i - 1 = b i - 1 + γ i by ring,
      Real.rpow_add_natCast h0.ne', Real.rpow_add_natCast h2.ne']
    push_cast; ring
  · rw [jacobiWeight, jacobiWeight, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

theorem pow_mul_jacobiWeight (a b : Fin n → ℝ) (β : Fin n →₀ ℕ) (x : Fin n → ℝ) :
    (∏ i, (x i : ℂ) ^ β i) * jacobiWeight a b x = jacobiWeight (fun i => a i + β i) b x := by
  have := mul_jacobiWeight a b β 0 x
  simpa using this

theorem jacobi_weightIntegrable {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    WeightIntegrable (jacobiWeight a b) := fun β => by
  simp only [pow_mul_jacobiWeight]
  exact jacobiWeight_integrable (fun i => add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)) hb

/-! ### Rational exponents -/

theorem semialgFun_jacobiWeight (a b : Fin n → ℚ) :
    SemialgFun (jacobiWeight (fun i => (a i : ℝ)) (fun i => (b i : ℝ))) := by
  classical
  rw [semialgFun_iff]
  have h1 : jacobiWeight (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) = fun x : Fin n → ℝ =>
      ∏ i, ((ArithVar.rpowQ (a i - 1) (x i) * ArithVar.rpowQ (b i - 1) (1 - x i) : ℝ) : ℂ) := by
    funext x
    rw [jacobiWeight_eq_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hx : x i ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx, ArithVar.rpowQ_of_pos _ hx.1,
        ArithVar.rpowQ_of_pos _ (sub_pos.2 hx.2), rBeta]
      push_cast; rfl
    · rw [indicator_of_notMem hx]
      simp only [mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with hx | hx
      · rw [ArithVar.rpowQ_of_nonpos _ hx]; simp
      · rw [ArithVar.rpowQ_of_nonpos _ (sub_nonpos.2 hx)]; simp
  rw [h1]
  refine Geo.SA.prod fun i _ => ?_
  have h2 := ArithVar.sa_rpowQ (a i - 1)
  have h3 := ArithVar.sa_rpowQ (b i - 1)
  sadef

theorem betaR_comm (a b : ℝ) : betaR a b = betaR b a := by
  rw [betaR, betaR, mul_comm, add_comm]

/-- `B(a,b)` is a positive rational number if `a, b > 0` are rational and one of them is an integer. -/
theorem betaR_rat {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hab : (∃ k : ℕ, a = k) ∨ ∃ k : ℕ, b = k) : ∃ q : ℚ, 0 < q ∧ betaR a b = q := by
  have key : ∀ a b : ℚ, 0 < a → 0 < b → (∃ k : ℕ, b = k) → ∃ q : ℚ, 0 < q ∧ betaR a b = q := by
    rintro a b ha hb ⟨k, rfl⟩
    have hk : k ≠ 0 := by rintro rfl; simp at hb
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have h1 : ((rising a (l + 1) : ℚ) : ℝ) = rising (a : ℝ) (l + 1) :=
      rising_map (Rat.castHom ℝ) a _
    have h2 : betaR (a : ℝ) ((l.succ : ℕ) : ℚ) = ((l.factorial / rising a (l + 1) : ℚ) : ℝ) := by
      have h3 := (Real.Gamma_pos_of_pos ha').ne'
      have h4 := (rising_pos ha' (l + 1)).ne'
      have h5 : Real.Gamma (((l.succ : ℕ) : ℚ) : ℝ) = l.factorial := by
        rw [← Real.Gamma_nat_eq_factorial]; push_cast; rfl
      rw [betaR, h5, Rat.cast_natCast, Gamma_add_eq_rising ha', Rat.cast_div, h1, Rat.cast_natCast]
      field_simp
    refine ⟨_, ?_, h2⟩
    have := betaR_pos ha' (b := ((l.succ : ℕ) : ℚ)) (by exact_mod_cast hb)
    rw [h2] at this
    exact_mod_cast this
  rcases hab with h | h
  · rw [betaR_comm]; exact key b a hb ha h
  · exact key a b ha hb h

theorem jacobi_mass_rat {a b : Fin n → ℚ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hab : ∀ i, (∃ k : ℕ, a i = k) ∨ ∃ k : ℕ, b i = k) :
    ∃ q : ℚ, 0 < q ∧ ∫ x, jacobiWeight (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) x = (q : ℂ) := by
  choose q hq hq' using fun i => betaR_rat (ha i) (hb i) (hab i)
  refine ⟨∏ i, q i, Finset.prod_pos fun i _ => hq i, ?_⟩
  rw [integral_jacobiWeight (fun i => by exact_mod_cast ha i) fun i => by exact_mod_cast hb i]
  simp only [hq']
  push_cast; rfl

theorem jacobi_moment_mem_Qbar {a b : Fin n → ℚ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hab : ∀ i, (∃ k : ℕ, a i = k) ∨ ∃ k : ℕ, b i = k) (β : Fin n →₀ ℕ) :
    ∫ x, (∏ i, (x i : ℂ) ^ β i) * jacobiWeight (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) x ∈
      KZ.Qbar := by
  simp only [pow_mul_jacobiWeight]
  obtain ⟨q, -, hq⟩ := jacobi_mass_rat (a := fun i => a i + β i) (b := b)
    (fun i => add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)) hb fun i =>
      (hab i).imp (fun ⟨k, hk⟩ => ⟨k + β i, by rw [hk]; push_cast; rfl⟩) id
  push_cast at hq
  rw [hq]
  exact KZ.Qbar.algebraMap_mem q

/-- **`cor:jacobi`.** -/
theorem corollary_jacobi {a b : Fin n → ℚ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hab : ∀ i, (∃ k : ℕ, a i = k) ∨ ∃ k : ℕ, b i = k)
    (hi : WeightIntegrable (jacobiWeight (fun i => (a i : ℝ)) (fun i => (b i : ℝ)))) :
    WeightConclusions (jacobiWeight (fun i => (a i : ℝ)) (fun i => (b i : ℝ))) hi := by
  obtain ⟨q, hq, hq'⟩ := jacobi_mass_rat ha hb hab
  have hQ : (q : ℂ) ∈ KZ.Qbar := KZ.Qbar.algebraMap_mem q
  refine theorem_weights (semialgFun_jacobiWeight a b) hi (fun h => ?_) fun β =>
    div_mem (jacobi_moment_mem_Qbar ha hb hab β) (hq' ▸ hQ)
  rw [hq'] at h
  exact hq.ne' (by exact_mod_cast eq_zero_of_piP hQ h)

/-- `𝔼_{a,b}(x^k) = ∏ (a_i)_{k_i}/(a_i+b_i)_{k_i}` (paper, (eq:beta)). -/
theorem jacobi_moment {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (k : Fin n →₀ ℕ) :
    ∫ x, (∏ i, (x i : ℂ) ^ k i) * jacobiWeight a b x =
      (∫ x, jacobiWeight a b x) *
        ((∏ i, rising (a i) (k i) / rising (a i + b i) (k i) : ℝ) : ℂ) := by
  simp only [pow_mul_jacobiWeight]
  rw [integral_jacobiWeight (fun i => add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)) hb,
    integral_jacobiWeight ha hb, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  simp only [fun i => betaR_add_nat (ha i) (hb i) (k i)]

end SemialgMoments

end
