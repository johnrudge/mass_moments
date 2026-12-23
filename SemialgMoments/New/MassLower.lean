module

public import SemialgMoments.Inhom
public import SemialgMoments.PolyGrowth
public import SemialgMoments.R.Pair
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# A lower bound for every non-zero moment (paper, Theorem 7.2)

`K` is a number field of degree `D` with an embedding `σ₀ : K →+* ℂ`, `f i, h i` are polynomials over
`K`, and `M_m = polyMoment (σ₀ f) (σ₀ h) m`.

* `conjNorm f = max_{σ,i} |σ f_i|₁`, `conjSumNorm h = max_σ Σ_i |σ h_i|₁`,
  `lcmPow n d d' m = lcm(1,…,md+d'+1)^n`.
* `lower_bound`: `M_m = 0` or `|M_m| ≥ (A^m B q_m)^{-D} (‖f‖^m ‖h‖)^{-(D-1)}`.
* `lower_limsup_four`: `limsup |M_m|^{1/m} ≥ A^{-D} 4^{-ndD} ‖f‖^{-(D-1)}`.
* `lower_limsup_exp`: the same with `e` in place of `4`, if `log lcm(1,…,N) / N → 1`.
-/

open MeasureTheory Set Filter Topology Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Integrals of polynomials over a field of characteristic zero -/

/-- The integral over the cube, as an element of the coefficient field. -/
def cubeIntK {K : Type*} [Field K] {n : ℕ} (g : MvPolynomial (Fin n) K) : K :=
  ∑ s ∈ g.support, AddMonoidAlgebra.coeff g s / ∏ i, ((s i : K) + 1)

theorem map_cubeIntK {K : Type*} [Field K] {n : ℕ} (σ : K →+* ℂ) (g : MvPolynomial (Fin n) K) :
    σ (cubeIntK g) = Qbar.cubeIntC (MvPolynomial.map σ g) := by
  rw [Qbar.cubeIntC_eq_sum_of_subset _ (MvPolynomial.support_map_subset σ g), cubeIntK, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_div₀, map_prod, MvPolynomial.coeff_map]
  simp

theorem norm_evR_le {n : ℕ} (p : MvPolynomial (Fin n) ℂ) {x : Fin n → ℝ} (hx : x ∈ Icc 0 1) :
    ‖evR p x‖ ≤ l1 p := by
  rw [evR, MvPolynomial.eval_eq', l1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hx.1 i)]
  exact pow_le_one₀ (hx.1 i) (hx.2 i)

theorem norm_polyMoment_le {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ) {F : ℝ}
    (hF : ∀ i, l1 (f i) ≤ F) (m : ℕ) : ‖polyMoment f h m‖ ≤ F ^ m * ∑ i, l1 (h i) := by
  rw [polyMoment, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : Fin (n i) → ℝ) 1)
    (f := fun x => evR (f i) x ^ m * evR (h i) x) (C := F ^ m * l1 (h i))
    isCompact_Icc.measure_lt_top (fun x hx => by
      rw [norm_mul, norm_pow]
      have := (norm_evR_le (f i) hx).trans (hF i)
      gcongr
      · exact pow_nonneg ((norm_nonneg _).trans this) _
      · exact norm_evR_le (h i) hx)
  simpa [Measure.real, Real.volume_Icc_pi] using h1

/-! ## Integrality -/

section

variable {K : Type*} [Field K] {n : ℕ}

theorem integral_coeff_mul {f g : MvPolynomial (Fin n) K} (hf : ∀ s, IsIntegral ℤ (AddMonoidAlgebra.coeff f s))
    (hg : ∀ s, IsIntegral ℤ (AddMonoidAlgebra.coeff g s)) (s : Fin n →₀ ℕ) : IsIntegral ℤ (AddMonoidAlgebra.coeff (f * g) s) := by
  classical
  rw [MvPolynomial.coeff_mul]
  exact IsIntegral.sum _ fun p _ => (hf _).mul (hg _)

theorem integral_coeff_pow {f : MvPolynomial (Fin n) K} (hf : ∀ s, IsIntegral ℤ (AddMonoidAlgebra.coeff f s))
    (m : ℕ) : ∀ s, IsIntegral ℤ (AddMonoidAlgebra.coeff (f ^ m) s) := by
  classical
  induction m with
  | zero =>
    intro s
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | succ m ih => rw [pow_succ]; exact integral_coeff_mul ih hf

theorem prod_dvd_lcmUpto {e N : ℕ} (hN : n ≤ N) {s : Fin n → ℕ} (hs : ∀ j, s j ≤ e) :
    ∏ j, (s j + 1) ∣ Nat.lcmUpto (e + 1) ^ N := by
  refine dvd_trans ?_ (pow_dvd_pow _ hN)
  have : Nat.lcmUpto (e + 1) ^ n = ∏ _j : Fin n, Nat.lcmUpto (e + 1) := by simp
  rw [this]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨by omega, by have := hs j; omega⟩)

theorem isIntegral_cubeIntK [CharZero K] {g : MvPolynomial (Fin n) K} {c : K} {e N : ℕ}
    (hN : n ≤ N) (hc : ∀ s, IsIntegral ℤ (c * AddMonoidAlgebra.coeff g s)) (hs : ∀ s ∈ g.support, ∀ j, s j ≤ e) :
    IsIntegral ℤ (c * (Nat.lcmUpto (e + 1) ^ N : ℕ) * cubeIntK g) := by
  rw [cubeIntK, Finset.mul_sum]
  refine IsIntegral.sum _ fun s hs' => ?_
  obtain ⟨k, hk⟩ := prod_dvd_lcmUpto hN (hs s hs')
  have h0 : ∏ j, ((s j : K) + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_add_one_ne_zero _
  have : c * (Nat.lcmUpto (e + 1) ^ N : ℕ) * (AddMonoidAlgebra.coeff g s / ∏ i, ((s i : K) + 1)) =
      c * AddMonoidAlgebra.coeff g s * (k : ℕ) := by
    rw [hk]; push_cast; field_simp
  rw [this]
  exact (hc s).mul (isIntegral_natCast k)

end

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of a non-zero algebraic integer is at least `1`. -/
theorem one_le_prod_embeddings {γ : K} (hγ : IsIntegral ℤ γ) (h0 : γ ≠ 0) :
    1 ≤ ∏ σ : K →+* ℂ, ‖σ γ‖ := by
  have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ γ
  have h2 : IsIntegral ℤ (Algebra.norm ℚ γ) := Algebra.isIntegral_norm ℚ hγ
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  have h3 : Algebra.norm ℚ γ ≠ 0 := Algebra.norm_ne_zero_iff.2 h0
  have hz0 : z ≠ 0 := by rintro rfl; exact h3 (by rw [← hz]; simp)
  have h4 : ∏ σ : K →+* ℂ, σ γ = ((z : ℤ) : ℂ) := by
    rw [← (RingHom.equivRatAlgHom K ℂ).symm.prod_comp]
    rw [← hz] at h1
    simpa using h1.symm
  rw [← norm_prod, h4, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz0

variable {r : ℕ} {n : Fin r → ℕ}

/-- `‖f‖ = max_{σ,i} |σ(f_i)|₁`, with `σ` in the embeddings `K → ℂ`. -/
def conjNorm (f : ∀ i, MvPolynomial (Fin (n i)) K) : ℝ :=
  ⨆ p : (K →+* ℂ) × Fin r, l1 (MvPolynomial.map p.1 (f p.2))

/-- `‖h‖ = max_σ Σ_i |σ(h_i)|₁`. -/
def conjSumNorm (h : ∀ i, MvPolynomial (Fin (n i)) K) : ℝ :=
  ⨆ σ : K →+* ℂ, ∑ i, l1 (MvPolynomial.map σ (h i))

/-- `q_m = lcm(1,2,…,md+d'+1)^n`. -/
def lcmPow (n d d' m : ℕ) : ℕ := (Finset.Icc 1 (m * d + d' + 1)).lcm id ^ n

theorem le_conjNorm (f : ∀ i, MvPolynomial (Fin (n i)) K) (σ : K →+* ℂ) (i : Fin r) :
    l1 (MvPolynomial.map σ (f i)) ≤ conjNorm f :=
  le_ciSup (f := fun p : (K →+* ℂ) × Fin r => l1 (MvPolynomial.map p.1 (f p.2)))
    (Set.finite_range _).bddAbove (σ, i)

theorem le_conjSumNorm (h : ∀ i, MvPolynomial (Fin (n i)) K) (σ : K →+* ℂ) :
    ∑ i, l1 (MvPolynomial.map σ (h i)) ≤ conjSumNorm h :=
  le_ciSup (f := fun σ : K →+* ℂ => ∑ i, l1 (MvPolynomial.map σ (h i)))
    (Set.finite_range _).bddAbove σ

theorem conjNorm_nonneg (f : ∀ i, MvPolynomial (Fin (n i)) K) : 0 ≤ conjNorm f :=
  Real.iSup_nonneg fun _ => l1_nonneg _

theorem conjSumNorm_nonneg (h : ∀ i, MvPolynomial (Fin (n i)) K) : 0 ≤ conjSumNorm h :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => l1_nonneg _

theorem norm_conj_moment_le (f h : ∀ i, MvPolynomial (Fin (n i)) K) (σ : K →+* ℂ) (m : ℕ) :
    ‖polyMoment (fun i => MvPolynomial.map σ (f i)) (fun i => MvPolynomial.map σ (h i)) m‖ ≤
      conjNorm f ^ m * conjSumNorm h :=
  (norm_polyMoment_le _ _ (le_conjNorm f σ) m).trans
    (mul_le_mul_of_nonneg_left (le_conjSumNorm h σ) (pow_nonneg (conjNorm_nonneg f) _))

/-- **paper, Theorem 7.2, first part.** Let `K` be a number field of degree `D`, `σ₀ : K → ℂ` an
embedding, `f_i, h_i` polynomials over `K` of degree at most `d`, `d'` in each variable, `A, B ≥ 1`
integers such that the coefficients of `A f_i` and `B h_i` are algebraic integers, and `n ≥ n_i`. Then
for every `m`, either `M_m = 0` or `|M_m| ≥ (A^m B q_m)^{-D} (‖f‖^m ‖h‖)^{-(D-1)}`. -/
theorem lower_bound (σ₀ : K →+* ℂ) (f h : ∀ i, MvPolynomial (Fin (n i)) K) {d d' A B N : ℕ}
    (hN : ∀ i, n i ≤ N)
    (hd : ∀ i j, (f i).degreeOf j ≤ d) (hd' : ∀ i j, (h i).degreeOf j ≤ d')
    (hA : ∀ i s, IsIntegral ℤ ((A : K) * AddMonoidAlgebra.coeff (f i) s))
    (hB : ∀ i s, IsIntegral ℤ ((B : K) * AddMonoidAlgebra.coeff (h i) s)) (m : ℕ) :
    polyMoment (fun i => MvPolynomial.map σ₀ (f i)) (fun i => MvPolynomial.map σ₀ (h i)) m = 0 ∨
    (((A : ℝ) ^ m * B * lcmPow N d d' m) ^ Module.finrank ℚ K)⁻¹ *
        ((conjNorm f ^ m * conjSumNorm h) ^ (Module.finrank ℚ K - 1))⁻¹ ≤
      ‖polyMoment (fun i => MvPolynomial.map σ₀ (f i)) (fun i => MvPolynomial.map σ₀ (h i)) m‖ := by
  classical
  let μ : K := ∑ i, cubeIntK (f i ^ m * h i)
  have hμ : ∀ σ : K →+* ℂ, σ μ =
      polyMoment (fun i => MvPolynomial.map σ (f i)) (fun i => MvPolynomial.map σ (h i)) m := by
    intro σ
    rw [polyMoment_eq_cubeIntC, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_cubeIntK, map_mul, map_pow]
  rw [← hμ]
  rcases eq_or_ne μ 0 with h0 | h0
  · left; rw [h0, map_zero]
  right
  let Q : ℕ := A ^ m * B * lcmPow N d d' m
  have hint : IsIntegral ℤ ((Q : K) * μ) := by
    rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun i _ => ?_
    have h1 := isIntegral_cubeIntK (g := f i ^ m * h i) (c := (A : K) ^ m * B) (e := m * d + d')
      (hN i) (fun s => ?_) (fun s hs j => ?_)
    · simpa only [Q, lcmPow, Nat.lcmUpto, Nat.cast_mul, Nat.cast_pow] using h1
    · have h2 := integral_coeff_mul (integral_coeff_pow (f := MvPolynomial.C (A : K) * f i)
        (fun s => by rw [MvPolynomial.coeff_C_mul]; exact hA i s) m)
        (g := MvPolynomial.C (B : K) * h i)
        (fun s => by rw [MvPolynomial.coeff_C_mul]; exact hB i s) s
      have h3 : (MvPolynomial.C (A : K) * f i) ^ m * (MvPolynomial.C (B : K) * h i) =
          MvPolynomial.C ((A : K) ^ m * B) * (f i ^ m * h i) := by
        rw [map_mul, map_pow]; ring
      rwa [h3, MvPolynomial.coeff_C_mul] at h2
    · refine (MvPolynomial.monomial_le_degreeOf j hs).trans ((MvPolynomial.degreeOf_mul_le _ _ _).trans ?_)
      exact add_le_add ((MvPolynomial.degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left m (hd i j)))
        (hd' i j)
  by_cases hQ0 : Q = 0
  · have h1 : (A : ℝ) ^ m * B * lcmPow N d d' m = 0 := by exact_mod_cast hQ0
    rw [h1, zero_pow Module.finrank_pos.ne', inv_zero, zero_mul]
    exact norm_nonneg _
  have hQpos : (0 : ℝ) < (A : ℝ) ^ m * B * lcmPow N d d' m := by
    exact_mod_cast Nat.pos_of_ne_zero hQ0
  have h1 := one_le_prod_embeddings hint (mul_ne_zero (by exact_mod_cast hQ0) h0)
  have h2 : ∀ σ : K →+* ℂ, ‖σ ((Q : K) * μ)‖ = (A : ℝ) ^ m * B * lcmPow N d d' m * ‖σ μ‖ := by
    intro σ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    simp [Q]
  simp_rw [h2] at h1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, NumberField.Embeddings.card,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ₀)] at h1
  have h3 : ∏ σ ∈ Finset.univ.erase σ₀, ‖σ μ‖ ≤
      (conjNorm f ^ m * conjSumNorm h) ^ (Module.finrank ℚ K - 1) := by
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (g := fun _ =>
      conjNorm f ^ m * conjSumNorm h) fun σ _ => ?_).trans (le_of_eq ?_)
    · rw [hμ]; exact norm_conj_moment_le f h σ m
    · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        NumberField.Embeddings.card]
  have hF : 0 ≤ conjNorm f ^ m * conjSumNorm h :=
    mul_nonneg (pow_nonneg (conjNorm_nonneg f) _) (conjSumNorm_nonneg h)
  have h4 : 1 ≤ ((A : ℝ) ^ m * B * lcmPow N d d' m) ^ Module.finrank ℚ K *
      (‖σ₀ μ‖ * (conjNorm f ^ m * conjSumNorm h) ^ (Module.finrank ℚ K - 1)) :=
    h1.trans (by gcongr)
  rcases (pow_nonneg hF (Module.finrank ℚ K - 1)).eq_or_lt with h5 | h5
  · rw [← h5, inv_zero, mul_zero]; exact norm_nonneg _
  rw [← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1 : ℝ) ≤ _ := h4
    _ = _ := by ring

end NumberField

/-! ## Bounds for `lcm(1,…,N)` -/

/-- `lcm(1,…,N) ≤ e^{(κ+o(1))N}`. -/
def LcmRate (κ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ N : ℕ in atTop, Real.log ((Finset.Icc 1 N).lcm id : ℕ) ≤ (κ + ε) * N

/-- Chebyshev's bound, from Mathlib: `lcm(1,…,N) ≤ 4^{(1+o(1))N}`. -/
theorem lcmRate_log_four : LcmRate (Real.log 4) := by
  intro ε hε
  have h1 := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (show (0 : ℝ) < ε / 2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with N hN hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h2 := Chebyshev.psi_le hN1'
  rw [Chebyshev.psi_eq_log_lcmUpto] at h2
  refine h2.trans ?_
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_nonneg hN1'),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hN
  have h3 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
  have h4 : √(N : ℝ) * Real.log N ≤ √(N : ℝ) * (ε / 2 * √(N : ℝ)) :=
    mul_le_mul_of_nonneg_left hN (Real.sqrt_nonneg _)
  nlinarith

/-- The prime number theorem in the form `log lcm(1,…,N) / N → 1` gives the rate `1`. -/
theorem lcmRate_one (hPNT : Tendsto (fun N : ℕ =>
    Real.log ((Finset.Icc 1 N).lcm id : ℕ) / N) atTop (𝓝 1)) : LcmRate 1 := by
  intro ε hε
  filter_upwards [hPNT.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith)),
    eventually_ge_atTop 1] with N hN hN1
  have : (0 : ℝ) < N := by exact_mod_cast hN1
  exact ((div_lt_iff₀ this).1 hN).le

theorem LcmRate.exists_bound {κ : ℝ} (hκ : LcmRate κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ C * Real.exp ((κ + ε) * N) := by
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (hκ ε hε)
  let L : ℕ → ℝ := fun N => (((Finset.Icc 1 N).lcm id : ℕ) : ℝ)
  have hL : ∀ N, 0 < L N := fun N => Nat.cast_pos.2 (Nat.lcmUpto_pos N)
  let D : ℕ → ℝ := fun N => L N / Real.exp ((κ + ε) * N)
  have hD : ∀ N, 0 ≤ D N := fun N => by have := hL N; positivity
  refine ⟨1 + ∑ N ∈ Finset.range N₀, D N, by
    have := Finset.sum_nonneg fun N (_ : N ∈ Finset.range N₀) => hD N
    linarith, fun N => ?_⟩
  have hs := Finset.sum_nonneg fun N (_ : N ∈ Finset.range N₀) => hD N
  rw [← div_le_iff₀ (Real.exp_pos _)]
  change D N ≤ _
  by_cases hN : N < N₀
  · have := Finset.single_le_sum (f := D) (fun N _ => hD N) (Finset.mem_range.2 hN)
    linarith
  · have h1 := h N (not_lt.1 hN)
    rw [Real.log_le_iff_le_exp (hL N)] at h1
    have : D N ≤ 1 := (div_le_one (Real.exp_pos _)).2 h1
    linarith

/-! ## The upper limit -/

section

variable {K : Type*} [Field K] [NumberField K] {r : ℕ} {n : Fin r → ℕ}

/-- The lower bound with an explicit exponential rate. -/
theorem lower_bound_exp {κ : ℝ} (hκ : LcmRate κ) (σ₀ : K →+* ℂ)
    (f h : ∀ i, MvPolynomial (Fin (n i)) K) {d d' A B N : ℕ} (hB1 : 1 ≤ B) (hN : ∀ i, n i ≤ N)
    (hd : ∀ i j, (f i).degreeOf j ≤ d) (hd' : ∀ i j, (h i).degreeOf j ≤ d')
    (hA : ∀ i s, IsIntegral ℤ ((A : K) * AddMonoidAlgebra.coeff (f i) s))
    (hB : ∀ i s, IsIntegral ℤ ((B : K) * AddMonoidAlgebra.coeff (h i) s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ m,
      polyMoment (fun i => MvPolynomial.map σ₀ (f i)) (fun i => MvPolynomial.map σ₀ (h i)) m = 0 ∨
      c * (((A : ℝ) ^ Module.finrank ℚ K)⁻¹ * Real.exp (-((κ + ε) * N * d * Module.finrank ℚ K)) *
        (conjNorm f ^ (Module.finrank ℚ K - 1))⁻¹) ^ m ≤
      ‖polyMoment (fun i => MvPolynomial.map σ₀ (f i)) (fun i => MvPolynomial.map σ₀ (h i)) m‖ := by
  obtain ⟨C, hC1, hC⟩ := hκ.exists_bound hε
  set D := Module.finrank ℚ K with hD
  set F := conjNorm f
  set H := conjSumNorm h
  have hF : 0 ≤ F := conjNorm_nonneg f
  have hH : 0 ≤ H := conjSumNorm_nonneg h
  let C₁ : ℝ := (C * Real.exp ((κ + ε) * (d' + 1))) ^ N
  have hC0 : 0 < C := by linarith
  have hC₁ : 0 < C₁ := by positivity
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB1
  have hq : ∀ m, (lcmPow N d d' m : ℝ) ≤ C₁ * Real.exp ((κ + ε) * N * d) ^ m := by
    intro m
    have h1 := hC (m * d + d' + 1)
    have h2 : (lcmPow N d d' m : ℝ) ≤ (C * Real.exp ((κ + ε) * (m * d + d' + 1 : ℕ))) ^ N := by
      rw [lcmPow, Nat.cast_pow]; gcongr
    refine h2.trans (le_of_eq ?_)
    simp only [C₁, mul_pow, ← Real.exp_nat_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  rcases hH.eq_or_lt with hH0 | hH0
  · refine ⟨1, one_pos, fun m => Or.inl ?_⟩
    have := norm_conj_moment_le f h σ₀ m
    rw [show conjSumNorm h = 0 from hH0.symm, mul_zero] at this
    exact norm_le_zero_iff.1 this
  refine ⟨((B * C₁) ^ D)⁻¹ * (H ^ (D - 1))⁻¹, by positivity, fun m => ?_⟩
  rcases lower_bound σ₀ f h hN hd hd' hA hB m with h1 | h1
  · exact Or.inl h1
  refine Or.inr <| le_trans (le_of_eq ?_)
    (le_trans (a := ((((A : ℝ) ^ m * B * (C₁ * Real.exp ((κ + ε) * N * d) ^ m)) ^ D)⁻¹ *
      ((F ^ m * H) ^ (D - 1))⁻¹)) ?_ h1)
  · have e1 : Real.exp (-((κ + ε) * N * d * D)) = (Real.exp ((κ + ε) * N * d) ^ D)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_nat_mul]; congr 2; ring
    rw [e1]
    simp only [mul_pow, mul_inv, inv_pow, ← pow_mul, mul_comm m]
    ring
  · rcases Nat.eq_zero_or_pos (A ^ m) with hA0 | hA0
    · have : (A : ℝ) ^ m = 0 := by exact_mod_cast hA0
      simp [this, (Module.finrank_pos (R := ℚ) (M := K)).ne', hD]
    · have hA0' : (0 : ℝ) < (A : ℝ) ^ m := by exact_mod_cast hA0
      have hq0 : (0 : ℝ) < lcmPow N d d' m := by
        exact_mod_cast pow_pos (Nat.lcmUpto_pos (m * d + d' + 1)) N
      gcongr
      exact hq m

/-- The upper limit, for any admissible rate. -/
theorem lower_limsup {κ : ℝ} (hκ : LcmRate κ) (σ₀ : K →+* ℂ)
    (f h : ∀ i, MvPolynomial (Fin (n i)) K) {d d' A B N : ℕ} (hB1 : 1 ≤ B) (hN : ∀ i, n i ≤ N)
    (hd : ∀ i j, (f i).degreeOf j ≤ d) (hd' : ∀ i j, (h i).degreeOf j ≤ d')
    (hA : ∀ i s, IsIntegral ℤ ((A : K) * AddMonoidAlgebra.coeff (f i) s))
    (hB : ∀ i s, IsIntegral ℤ ((B : K) * AddMonoidAlgebra.coeff (h i) s))
    (hf : ∀ i, f i ≠ 0)
    (hne : ∃ m, polyMoment (fun i => MvPolynomial.map σ₀ (f i))
      (fun i => MvPolynomial.map σ₀ (h i)) m ≠ 0) :
    ((A : ℝ) ^ Module.finrank ℚ K)⁻¹ * Real.exp (-(κ * N * d * Module.finrank ℚ K)) *
        (conjNorm f ^ (Module.finrank ℚ K - 1))⁻¹ ≤
      limsupRoot (polyMoment (fun i => MvPolynomial.map σ₀ (f i))
        (fun i => MvPolynomial.map σ₀ (h i))) := by
  set M := polyMoment (fun i => MvPolynomial.map σ₀ (f i)) (fun i => MvPolynomial.map σ₀ (h i)) with hM
  let T : ℝ → ℝ := fun ε => ((A : ℝ) ^ Module.finrank ℚ K)⁻¹ *
    Real.exp (-((κ + ε) * N * d * Module.finrank ℚ K)) * (conjNorm f ^ (Module.finrank ℚ K - 1))⁻¹
  have hT0 : T 0 = ((A : ℝ) ^ Module.finrank ℚ K)⁻¹ *
      Real.exp (-(κ * N * d * Module.finrank ℚ K)) * (conjNorm f ^ (Module.finrank ℚ K - 1))⁻¹ := by
    simp only [T, add_zero]
  rw [← hT0]
  by_contra! hlt
  have hTc : Continuous T := by fun_prop
  obtain ⟨t, ht1, ht2⟩ := exists_between hlt
  obtain ⟨ε, hε, hεt⟩ : ∃ ε > 0, t < T ε := by
    have h1 := (hTc.tendsto 0).eventually (lt_mem_nhds ht2)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ / 2, by positivity, h2 (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)⟩
  obtain ⟨C, R, -, hR, hb⟩ := polyMoment_bound (fun i => MvPolynomial.map σ₀ (f i))
    (fun i => MvPolynomial.map σ₀ (h i))
  have ht0 : 0 < t := (limsupRoot_nonneg hb hR).trans_lt ht1
  obtain ⟨C', hC', hbt⟩ := bound_of_limsupRoot_lt hb hR ht1
  obtain ⟨c, hc, hlow⟩ := lower_bound_exp hκ σ₀ f h hB1 hN hd hd' hA hB hε
  have hf' : ∀ i, MvPolynomial.map σ₀ (f i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ σ₀.injective)).2 (hf i)
  have hgrow : Tendsto (fun m : ℕ => (T ε / t) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ht0).2 hεt)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hgrow.eventually_gt_atTop (C' / c))
  obtain ⟨j, hj⟩ := hne
  refine hj (theorem_poly_i _ _ hf' ⟨m₀, fun m hm => ?_⟩ j)
  by_contra hmne
  have h1 := ((hlow m).resolve_left hmne).trans (hbt m)
  have h2 := hm₀ m hm
  rw [div_pow, div_lt_div_iff₀ hc (by positivity)] at h2
  have h3 : c * T ε ^ m ≤ C' * t ^ m := h1
  linarith

/-- For algebraic coefficients there is a `C ≥ 1` with `M_m = 0` or `|M_m| ≥ C^{-m-1}`. -/
theorem exists_lower_const (σ₀ : K →+* ℂ) (f h : ∀ i, MvPolynomial (Fin (n i)) K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m,
      polyMoment (fun i => MvPolynomial.map σ₀ (f i)) (fun i => MvPolynomial.map σ₀ (h i)) m = 0 ∨
      (C ^ (m + 1))⁻¹ ≤
      ‖polyMoment (fun i => MvPolynomial.map σ₀ (f i)) (fun i => MvPolynomial.map σ₀ (h i)) m‖ := by
  classical
  -- common denominators
  have hden : ∀ S : Finset K, ∃ a : ℕ, 1 ≤ a ∧ ∀ x ∈ S, IsIntegral ℤ ((a : K) * x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, le_rfl, by simp⟩
    | insert x S _ ih =>
      obtain ⟨a, ha, h1⟩ := ih
      obtain ⟨z, hz, h2⟩ := IsAlgebraic.exists_integral_multiple
        ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x))
      refine ⟨a * z.natAbs, Nat.mul_pos ha (Int.natAbs_pos.2 hz), fun y hy => ?_⟩
      have h3 : IsIntegral ℤ ((z.natAbs : K) * x) := by
        have h4 : IsIntegral ℤ ((z : K) * x) := by rwa [zsmul_eq_mul] at h2
        rcases Int.natAbs_eq z with h5 | h5
        · rw [h5] at h4; simpa using h4
        · rw [h5] at h4; simpa using h4.neg
      rcases Finset.mem_insert.1 hy with rfl | hy
      · push_cast; rw [mul_assoc]; exact (isIntegral_natCast a).mul h3
      · push_cast; rw [mul_right_comm]; exact (h1 y hy).mul (isIntegral_natCast _)
  have hdenp : ∀ p : ∀ i, MvPolynomial (Fin (n i)) K, ∃ a : ℕ, 1 ≤ a ∧
      ∀ i s, IsIntegral ℤ ((a : K) * AddMonoidAlgebra.coeff (p i) s) := by
    intro p
    obtain ⟨a, ha, h1⟩ := hden (Finset.univ.biUnion fun i =>
      (p i).support.image fun s => AddMonoidAlgebra.coeff (p i) s)
    refine ⟨a, ha, fun i s => ?_⟩
    by_cases hs : s ∈ (p i).support
    · exact h1 _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩)
    · rw [MvPolynomial.notMem_support_iff.1 hs, mul_zero]; exact isIntegral_zero
  obtain ⟨A, hA1, hA⟩ := hdenp f
  obtain ⟨B, hB1, hB⟩ := hdenp h
  have hdeg : ∀ p : ∀ i, MvPolynomial (Fin (n i)) K, ∃ d, ∀ i j, (p i).degreeOf j ≤ d := fun p =>
    ⟨Finset.univ.sup fun i => (p i).totalDegree, fun i j =>
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans
        (Finset.le_sup (f := fun i => (p i).totalDegree) (Finset.mem_univ i))⟩
  obtain ⟨d, hd⟩ := hdeg f
  obtain ⟨d', hd'⟩ := hdeg h
  obtain ⟨c, hc, hlow⟩ := lower_bound_exp lcmRate_log_four σ₀ f h hB1
    (N := Finset.univ.sup n) (fun i => Finset.le_sup (Finset.mem_univ i)) hd hd' hA hB one_pos
  set T := ((A : ℝ) ^ Module.finrank ℚ K)⁻¹ *
    Real.exp (-((Real.log 4 + 1) * (Finset.univ.sup n : ℕ) * d * Module.finrank ℚ K)) *
      (conjNorm f ^ (Module.finrank ℚ K - 1))⁻¹
  have hT0 : 0 ≤ T := by have := conjNorm_nonneg f; positivity
  rcases hT0.eq_or_lt with hT | hT
  · -- `‖f‖ = 0`: only `M_0` can be non-zero
    have hF0 : conjNorm f = 0 := by
      have hA0 : (0 : ℝ) < A := by exact_mod_cast hA1
      have h1 : (conjNorm f ^ (Module.finrank ℚ K - 1))⁻¹ = 0 := by
        by_contra h2
        exact (mul_ne_zero (mul_ne_zero (by positivity) (Real.exp_ne_zero _)) h2) hT.symm
      exact eq_zero_of_pow_eq_zero (inv_eq_zero.1 h1)
    refine ⟨max 1 c⁻¹, le_max_left _ _, fun m => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine (hlow 0).imp_right fun h1 => le_trans ?_ h1
      rw [pow_zero, mul_one, zero_add, pow_one]
      exact inv_le_of_inv_le₀ hc (le_max_right _ _)
    · left
      have := norm_conj_moment_le f h σ₀ m
      rw [hF0, zero_pow hm.ne', zero_mul] at this
      exact norm_le_zero_iff.1 this
  · refine ⟨max 1 (max c⁻¹ T⁻¹), le_max_left _ _, fun m => (hlow m).imp_right fun h1 => le_trans ?_ h1⟩
    have hC0 : (0 : ℝ) < max 1 (max c⁻¹ T⁻¹) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h2 : (max 1 (max c⁻¹ T⁻¹))⁻¹ ≤ c :=
      inv_le_of_inv_le₀ hc ((le_max_left _ _).trans (le_max_right _ _))
    have h3 : (max 1 (max c⁻¹ T⁻¹))⁻¹ ≤ T :=
      inv_le_of_inv_le₀ hT ((le_max_right _ _).trans (le_max_right _ _))
    rw [pow_succ, mul_inv, mul_comm, ← inv_pow]
    gcongr

end

/-- The same for complex polynomials with algebraic coefficients: there is a `C ≥ 1` such that for
every `m` either `M_m = 0` or `|M_m| ≥ C^{-m-1}`. -/
theorem exists_lower_const_qbar {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i s, AddMonoidAlgebra.coeff (f i) s ∈ KZ.Qbar)
    (hh : ∀ i s, AddMonoidAlgebra.coeff (h i) s ∈ KZ.Qbar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m, polyMoment f h m = 0 ∨ (C ^ (m + 1))⁻¹ ≤ ‖polyMoment f h m‖ := by
  classical
  let co : (∀ i, MvPolynomial (Fin (n i)) ℂ) → Finset ℂ := fun p => Finset.univ.biUnion fun i =>
    (p i).support.image fun s => AddMonoidAlgebra.coeff (p i) s
  have hco : ∀ p : ∀ i, MvPolynomial (Fin (n i)) ℂ,
      (∀ i s, AddMonoidAlgebra.coeff (p i) s ∈ KZ.Qbar) → ∀ x ∈ co p, x ∈ KZ.Qbar := by
    intro p hp x hx
    obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
    exact hp i s
  let S : Set ℂ := ↑(co f ∪ co h)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have hfin : FiniteDimensional ℚ K := by
    have : Finite S := (Finset.finite_toSet _).to_subtype
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    have hx' : x ∈ KZ.Qbar := by
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h1 | h1
      · exact hco f hf x h1
      · exact hco h hh x h1
    exact (mem_algebraicClosure_iff.1 hx').isIntegral
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfin }
  have hlift : ∀ p : ∀ i, MvPolynomial (Fin (n i)) ℂ, (∀ x ∈ co p, x ∈ S) →
      ∃ q : ∀ i, MvPolynomial (Fin (n i)) K, ∀ i, MvPolynomial.map (algebraMap K ℂ) (q i) = p i := by
    intro p hp
    refine Classical.skolem (p := fun i (q : MvPolynomial (Fin (n i)) K) =>
      MvPolynomial.map (algebraMap K ℂ) q = p i) |>.1 fun i => ?_
    have h1 : ∀ s, AddMonoidAlgebra.coeff (p i) s ∈ K := by
      intro s
      by_cases hs : s ∈ (p i).support
      · exact IntermediateField.subset_adjoin ℚ S (hp _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩))
      · rw [MvPolynomial.notMem_support_iff.1 hs]; exact zero_mem K
    refine ⟨∑ s ∈ (p i).support, MvPolynomial.monomial s ⟨_, h1 s⟩, ?_⟩
    rw [map_sum]
    conv_rhs => rw [(p i).as_sum]
    exact Finset.sum_congr rfl fun s _ => MvPolynomial.map_monomial _ _ _
  obtain ⟨f', hf'⟩ := hlift f fun x hx => Finset.mem_coe.2 (Finset.mem_union_left _ hx)
  obtain ⟨h', hh'⟩ := hlift h fun x hx => Finset.mem_coe.2 (Finset.mem_union_right _ hx)
  obtain ⟨C, hC, h1⟩ := exists_lower_const (algebraMap K ℂ) f' h'
  simp only [hf', hh'] at h1
  exact ⟨C, hC, h1⟩

end SemialgMoments

end
