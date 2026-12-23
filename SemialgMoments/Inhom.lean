module

public import SemialgMoments.PolyGrowth
public import SemialgMoments.Factorial
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Terms of lower degree in the factorial conjecture (paper, `thm:inhom`)

`theorem_inhom`: for `f = p(x) + R(x₁+…+x_a, y)` with `p ≠ 0` homogeneous of degree `d ≥ 1` and
`deg R < d`, the numbers `L(f^m)/(dm+a-1)!` and `L(p^m)/(dm+a-1)!` have the same, positive, upper
limit of `m`-th roots. Here `L` is `factorialL`.
-/

open MvPolynomial Filter Topology Finset
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ### The analytic part -/

theorem limsupRoot_le {M : ℕ → ℂ} {C s : ℝ} (hs : 0 ≤ s) (h : ∀ m, ‖M m‖ ≤ C * s ^ m) :
    limsupRoot M ≤ s := by
  have h1 : Tendsto (fun m : ℕ => max C 1 ^ (1 / (m : ℝ)) * s) atTop (𝓝 (max C 1 ^ (0 : ℝ) * s)) :=
    ((tendsto_const_nhds.rpow (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Or.inl (by positivity)))).mul_const s
  rw [Real.rpow_zero, one_mul] at h1
  rw [← h1.limsup_eq]
  refine limsup_le_limsup ?_ ?_ h1.isBoundedUnder_le
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    calc ‖M m‖ ^ (1 / (m : ℝ)) ≤ (max C 1 * s ^ m) ^ (1 / (m : ℝ)) := by
          refine Real.rpow_le_rpow (norm_nonneg _) ((h m).trans ?_) (by positivity)
          gcongr; exact le_max_left _ _
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hs, mul_one_div_cancel hm0, Real.rpow_one]
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun m => by positivity

theorem antidiagonal_exp_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ∑ p ∈ antidiagonal m, x ^ p.1 / p.1 ! ≤ Real.exp x := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Real.sum_le_exp_of_nonneg hx _

theorem conv_upper {a B : ℕ → ℂ} {θ : ℕ → ℕ → ℂ} {A C s : ℝ} (hA : 0 ≤ A) (hs : 0 < s)
    (hC : 0 ≤ C)
    (hθ : ∀ m K, ‖θ m K‖ ≤ A ^ K / K !) (hB : ∀ m, B m = ∑ p ∈ antidiagonal m, θ m p.1 * a p.2)
    (ha : ∀ m, ‖a m‖ ≤ C * s ^ m) (m : ℕ) : ‖B m‖ ≤ C * Real.exp (A / s) * s ^ m := by
  rw [hB]
  calc _ ≤ ∑ p ∈ antidiagonal m, (A / s) ^ p.1 / p.1 ! * (C * s ^ m) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        rw [norm_mul]
        refine (mul_le_mul (hθ _ _) (ha _) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        rw [← mem_antidiagonal.1 hp, pow_add, div_pow]
        field_simp
    _ ≤ Real.exp (A / s) * (C * s ^ m) := by
        rw [← sum_mul]
        gcongr
        exact antidiagonal_exp_le (by positivity) m
    _ = _ := by ring

theorem binom_div {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (x y : 𝕜) (l : ℕ) :
    ∑ p ∈ antidiagonal l, x ^ p.1 / p.1 ! * (y ^ p.2 / p.2 !) = (x + y) ^ l / l ! := by
  rw [(Commute.all x y).add_pow', sum_div]
  refine sum_congr rfl fun p hp => ?_
  obtain rfl := mem_antidiagonal.1 hp
  have h := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  rw [← Nat.choose_symm_add] at h
  have h1 : ((p.1 + p.2)! : 𝕜) = (p.1 + p.2).choose p.1 * p.1 ! * p.2 ! := by exact_mod_cast h.symm
  have h2 : (p.1 ! : 𝕜) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
  have h3 : (p.2 ! : 𝕜) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
  have h4 : ((p.1 + p.2).choose p.1 : 𝕜) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [h1, nsmul_eq_mul]
  field_simp

/-- The inversion of the perturbed convolution, normalised. -/
theorem conv_lower_one {a B : ℕ → ℂ} {θ : ℕ → ℕ → ℂ} {A C : ℝ} {c : ℂ} (hC : 0 ≤ C)
    (hθ : ∀ m K, ‖θ m K‖ ≤ A ^ K / K !)
    (hlim : ∀ K, Tendsto (fun m => θ m K) atTop (𝓝 (c ^ K / K !)))
    (hB : ∀ m, B m = ∑ p ∈ antidiagonal m, θ m p.1 * a p.2)
    (hb : ∀ m, ‖B m‖ ≤ C) : ∃ W, ∀ m, ‖a m‖ ≤ W := by
  let e : ℕ → ℕ → ℂ := fun m l =>
    ∑ p ∈ antidiagonal l, (-c) ^ p.1 / p.1 ! * θ (m - p.1) p.2
  let δ : ℕ → ℂ := fun l => ((-c) + c) ^ l / (l ! : ℂ)
  let G : ℕ → ℂ := fun m => ∑ p ∈ antidiagonal m, (-c) ^ p.1 / p.1 ! * B p.2
  have hnc : ∀ k : ℕ, ‖(-c) ^ k / (k ! : ℂ)‖ = ‖c‖ ^ k / k ! := fun k => by
    rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
  have hGb : ∀ m, ‖G m‖ ≤ Real.exp ‖c‖ * C := fun m => by
    calc _ ≤ ∑ p ∈ antidiagonal m, ‖c‖ ^ p.1 / p.1 ! * C := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
          rw [norm_mul, hnc]
          gcongr
          exact hb _
      _ ≤ _ := by
          rw [← sum_mul]; gcongr
          exact antidiagonal_exp_le (norm_nonneg _) m
  have hGe : ∀ m, G m = ∑ q ∈ antidiagonal m, e m q.1 * a q.2 := by
    intro m
    have h1 : G m = ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2,
        (-c) ^ p.1 / p.1 ! * θ (m - p.1) q.1 * a q.2 := by
      refine sum_congr rfl fun p hp => ?_
      have : p.2 = m - p.1 := by rw [← mem_antidiagonal.1 hp]; omega
      rw [hB, mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [← this]; ring
    rw [h1]
    simp only [e, sum_mul, sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩)
      (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩) <;> aesop (add simp [add_assoc, mul_assoc])
  have hel : ∀ l, Tendsto (fun m => e m l) atTop (𝓝 (δ l)) := by
    intro l
    simp only [δ]
    rw [← binom_div]
    exact tendsto_finsetSum _ fun p _ =>
      ((hlim p.2).comp (tendsto_sub_atTop_nat p.1)).const_mul _
  have heb : ∀ m l, ‖e m l‖ ≤ (‖c‖ + A) ^ l / l ! := by
    intro m l
    rw [← binom_div]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
    rw [norm_mul, hnc]
    gcongr
    exact hθ _ _
  have hδb : ∀ l, ‖δ l‖ ≤ (‖c‖ + A) ^ l / l ! := fun l =>
    le_of_tendsto (hel l).norm (Eventually.of_forall fun m => heb m l)
  have hsumb : Summable fun l : ℕ => 2 * ((‖c‖ + A) ^ l / l !) :=
    (Real.summable_pow_div_factorial _).mul_left 2
  have hdb : ∀ m l, ‖e m l - δ l‖ ≤ 2 * ((‖c‖ + A) ^ l / l !) := fun m l =>
    (norm_sub_le _ _).trans (by linarith [heb m l, hδb l])
  have hS : Tendsto (fun m => ∑' l, ‖e m l - δ l‖) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun m l => ‖e m l - δ l‖)
      (g := fun _ => (0 : ℝ)) hsumb (fun l => by
        have := ((hel l).sub_const (δ l)).norm
        rwa [sub_self, norm_zero] at this) (Eventually.of_forall fun m l => by
        rw [norm_norm]; exact hdb m l)
    rwa [tsum_zero] at this
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (hS.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num))
  have hδa : ∀ m, ∑ q ∈ antidiagonal m, δ q.1 * a q.2 = a m := by
    intro m
    rw [sum_eq_single (0, m)]
    · simp [δ]
    · rintro ⟨i, j⟩ hq hne
      have : i ≠ 0 := fun h => hne (by
        have := mem_antidiagonal.1 hq
        simp only at this
        ext <;> simp <;> omega)
      simp [δ, this]
    · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
  let W : ℝ := ∑ j ∈ range m₁, ‖a j‖ + 2 * (Real.exp ‖c‖ * C)
  have hW1 : 2 * (Real.exp ‖c‖ * C) ≤ W := by
    have : 0 ≤ ∑ j ∈ range m₁, ‖a j‖ := sum_nonneg fun _ _ => norm_nonneg _
    simp only [W]; linarith
  refine ⟨W, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_or_ge m m₁ with h | h
    · have := single_le_sum (f := fun j => ‖a j‖) (fun j _ => norm_nonneg _) (mem_range.2 h)
      have h2 : 0 ≤ Real.exp ‖c‖ * C := by positivity
      simp only [W]
      linarith
    · set V := max W ‖a m‖ with hV
      have hV0 : 0 ≤ V := (norm_nonneg _).trans (le_max_right _ _)
      have haV : ∀ j ≤ m, ‖a j‖ ≤ V := fun j hj => by
        rcases hj.lt_or_eq with h' | rfl
        · exact (ih j h').trans (le_max_left _ _)
        · exact le_max_right _ _
      have h1 : a m = G m - ∑ q ∈ antidiagonal m, (e m q.1 - δ q.1) * a q.2 := by
        simp only [sub_mul, sum_sub_distrib]
        rw [← hGe, hδa]; ring
      have h2 : ‖∑ q ∈ antidiagonal m, (e m q.1 - δ q.1) * a q.2‖ ≤ 1 / 2 * V := by
        calc _ ≤ ∑ q ∈ antidiagonal m, ‖e m q.1 - δ q.1‖ * V := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
              rw [norm_mul]
              gcongr
              exact haV _ (by have := mem_antidiagonal.1 hq; omega)
          _ ≤ _ := by
              rw [← sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
              gcongr
              exact ((hsumb.of_nonneg_of_le (fun _ => norm_nonneg _) (hdb m)).sum_le_tsum _
                fun _ _ => norm_nonneg _).trans (hm₁ m h)
      have h3 : ‖a m‖ ≤ Real.exp ‖c‖ * C + 1 / 2 * V := by
        conv_lhs => rw [h1]
        exact (norm_sub_le _ _).trans (add_le_add (hGb m) h2)
      rcases le_total W ‖a m‖ with h4 | h4
      · rw [hV, max_eq_right h4] at h3; linarith
      · rw [hV, max_eq_left h4] at h3; linarith

theorem conv_lower {a B : ℕ → ℂ} {θ : ℕ → ℕ → ℂ} {A C s : ℝ} {c : ℂ} (hs : 0 < s)
    (hC : 0 ≤ C) (hθ : ∀ m K, ‖θ m K‖ ≤ A ^ K / K !)
    (hlim : ∀ K, Tendsto (fun m => θ m K) atTop (𝓝 (c ^ K / K !)))
    (hB : ∀ m, B m = ∑ p ∈ antidiagonal m, θ m p.1 * a p.2)
    (hb : ∀ m, ‖B m‖ ≤ C * s ^ m) : ∃ W, ∀ m, ‖a m‖ ≤ W * s ^ m := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hn : ∀ m : ℕ, ‖(s : ℂ) ^ m‖ = s ^ m := fun m => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
  obtain ⟨W, hW⟩ := conv_lower_one (a := fun m => a m / (s : ℂ) ^ m)
    (B := fun m => B m / (s : ℂ) ^ m) (θ := fun m K => θ m K / (s : ℂ) ^ K) (A := A / s) (C := C)
    (c := c / s) hC (fun m K => by
      rw [norm_div, hn, div_pow, div_right_comm]
      gcongr
      exact hθ m K) (fun K => by
      have := (hlim K).div_const ((s : ℂ) ^ K)
      rwa [div_right_comm, ← div_pow] at this) (fun m => by
      rw [hB, sum_div]
      refine sum_congr rfl fun p hp => ?_
      rw [← mem_antidiagonal.1 hp, pow_add, div_mul_div_comm]) (fun m => by
      rw [norm_div, hn, div_le_iff₀ (by positivity)]; exact hb m)
  refine ⟨W, fun m => ?_⟩
  have := hW m
  rwa [norm_div, hn, div_le_iff₀ (by positivity)] at this

/-- The two sequences have the same upper limit of roots. -/
theorem conv_limsup {a B : ℕ → ℂ} {θ : ℕ → ℕ → ℂ} {A C R : ℝ} {c : ℂ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (ha : ∀ m, ‖a m‖ ≤ C * R ^ m)
    (hθ : ∀ m K, ‖θ m K‖ ≤ A ^ K / K !)
    (hlim : ∀ K, Tendsto (fun m => θ m K) atTop (𝓝 (c ^ K / K !)))
    (hB : ∀ m, B m = ∑ p ∈ antidiagonal m, θ m p.1 * a p.2) : limsupRoot B = limsupRoot a := by
  have hBb : ∀ m, ‖B m‖ ≤ C * Real.exp (A / (R + 1)) * (R + 1) ^ m :=
    conv_upper hA (by positivity) hC hθ hB fun m => (ha m).trans (by gcongr; linarith)
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
    have hs0 : 0 < s := (limsupRoot_nonneg ha hR).trans_lt hs
    obtain ⟨C', hC', h⟩ := bound_of_limsupRoot_lt ha hR hs
    exact limsupRoot_le hs0.le (conv_upper hA hs0 hC'.le hθ hB h)
  · refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
    have hs0 : 0 < s := (limsupRoot_nonneg hBb (by positivity)).trans_lt hs
    obtain ⟨C', hC', h⟩ := bound_of_limsupRoot_lt hBb (by positivity) hs
    obtain ⟨W, hW⟩ := conv_lower hs0 hC'.le hθ hlim hB h
    exact limsupRoot_le hs0.le hW

/-! ### The functional `L` -/

theorem factorialL_mul_inl_inr {a b : ℕ} (p : MvPolynomial (Fin a) ℂ) (q : MvPolynomial (Fin b) ℂ) :
    factorialL (Fin a ⊕ Fin b) (rename Sum.inl p * rename Sum.inr q) =
      factorialL _ p * factorialL _ q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h1 h2 => rw [map_add, add_mul, map_add, h1, h2, map_add, add_mul]
  | monomial α c =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ h1 h2 => rw [map_add, mul_add, map_add, h1, h2, map_add, mul_add]
    | monomial β e =>
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, factorialL_monomial, factorialL_monomial,
        factorialL_monomial, Fintype.prod_sum_type]
      have h1 : ∀ i : Fin a, (Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β :
          Fin a ⊕ Fin b →₀ ℕ) (Sum.inl i) = α i := fun i => by
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
      have h2 : ∀ i : Fin b, (Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β :
          Fin a ⊕ Fin b →₀ ℕ) (Sum.inr i) = β i := fun i => by
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
      simp only [h1, h2]
      ring

/-- `σ = x₁ + … + x_a`. -/
def sigmaX (a : ℕ) : MvPolynomial (Fin a) ℂ := ∑ i, X i

theorem factorialL_mul_sigma {a e : ℕ} {p : MvPolynomial (Fin a) ℂ} (hp : p.IsHomogeneous e) :
    factorialL _ (p * sigmaX a) = (e + a : ℕ) * factorialL _ p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [sum_mul, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  have h1 : ∑ i, α i = e := by
    rw [← hp (mem_support_iff.1 hα), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have h2 : ∀ i : Fin a, factorialL (Fin a) (monomial α (AddMonoidAlgebra.coeff p α) * X i) =
      (α i + 1 : ℕ) * factorialL (Fin a) (monomial α (AddMonoidAlgebra.coeff p α)) := by
    intro i
    rw [X, monomial_mul_monomial, factorialL_monomial, factorialL_monomial, mul_one,
      ← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => ((α j)! : ℂ)) (mem_univ i)]
    have h3 : ∀ j ∈ univ.erase i, (((α + Finsupp.single i 1 : Fin a →₀ ℕ) j)! : ℂ) = ((α j)! : ℂ) := fun j hj => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), add_zero]
    rw [prod_congr rfl h3, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
    push_cast; ring
  rw [sigmaX, mul_sum, map_sum]
  simp only [h2]
  rw [← sum_mul, ← Nat.cast_sum, sum_add_distrib, h1]
  simp

theorem isHomogeneous_sigmaX (a : ℕ) : (sigmaX a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X _ i

theorem factorialL_mul_sigma_pow {a e : ℕ} (ha : 1 ≤ a) {p : MvPolynomial (Fin a) ℂ}
    (hp : p.IsHomogeneous e) (η : ℕ) :
    factorialL _ (p * sigmaX a ^ η) =
      ((e + η + a - 1)! : ℂ) * (factorialL _ p / ((e + a - 1)! : ℂ)) := by
  induction η with
  | zero =>
    have : ((e + a - 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [pow_zero, mul_one, add_zero]; field_simp
  | succ η ih =>
    have h1 : (p * sigmaX a ^ η).IsHomogeneous (e + η) := by
      simpa using hp.mul ((isHomogeneous_sigmaX a).pow η)
    rw [pow_succ, ← mul_assoc, factorialL_mul_sigma h1, ih]
    have h2 : e + (η + 1) + a - 1 = (e + η + a - 1) + 1 := by omega
    have h3 : e + η + a - 1 + 1 = e + η + a := by omega
    rw [h2, Nat.factorial_succ, h3]
    push_cast; ring

/-! ### The lower order terms -/

/-- The substitution `σ ↦ x₁ + … + x_a`, `y_j ↦ y_j`. -/
def substR (a b : ℕ) : MvPolynomial (Option (Fin b)) ℂ →ₐ[ℂ] MvPolynomial (Fin a ⊕ Fin b) ℂ :=
  aeval fun o => o.elim (∑ i, X (Sum.inl i)) fun j => X (Sum.inr j)

/-- The factorials of the exponents of the `y_j`. -/
def yFact {b : ℕ} (s : Option (Fin b) →₀ ℕ) : ℕ := ∏ j, (s (some j))!

theorem substR_monomial {a b : ℕ} (s : Option (Fin b) →₀ ℕ) :
    substR a b (monomial s 1) =
      rename Sum.inl (sigmaX a ^ s none) * rename Sum.inr (monomial s.some 1) := by
  rw [substR, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option,
    map_one, one_mul, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [sigmaX, map_sum]

theorem factorialL_term {a b e : ℕ} (ha : 1 ≤ a) {p : MvPolynomial (Fin a) ℂ}
    (hp : p.IsHomogeneous e) (s : Option (Fin b) →₀ ℕ) :
    factorialL _ (rename Sum.inl p * substR a b (monomial s 1)) =
      ((e + s none + a - 1)! : ℂ) * yFact s * (factorialL _ p / ((e + a - 1)! : ℂ)) := by
  rw [substR_monomial, ← mul_assoc, ← map_mul, factorialL_mul_inl_inr,
    factorialL_mul_sigma_pow ha hp, factorialL_monomial, yFact]
  simp only [Finsupp.some_apply]
  push_cast; ring

theorem factorialL_mul_substR {a b e : ℕ} (ha : 1 ≤ a) {p : MvPolynomial (Fin a) ℂ}
    (hp : p.IsHomogeneous e) (q : MvPolynomial (Option (Fin b)) ℂ) :
    factorialL _ (rename Sum.inl p * substR a b q) =
      (∑ s ∈ q.support, AddMonoidAlgebra.coeff q s * (((e + s none + a - 1)! : ℂ) * yFact s)) *
        (factorialL _ p / ((e + a - 1)! : ℂ)) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum, mul_sum, map_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have : monomial s (AddMonoidAlgebra.coeff q s) = AddMonoidAlgebra.coeff q s • monomial s (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, mul_smul_comm, map_smul, factorialL_term ha hp, smul_eq_mul]
  ring

/-! ### The `ℓ¹` norm of a polynomial -/

/-- The sum of the absolute values of the coefficients. -/
def l1 {τ : Type*} (p : MvPolynomial τ ℂ) : ℝ := ∑ s ∈ p.support, ‖AddMonoidAlgebra.coeff p s‖

theorem l1_eq {τ : Type*} {p : MvPolynomial τ ℂ} {S : Finset (τ →₀ ℕ)} (h : p.support ⊆ S) :
    l1 p = ∑ s ∈ S, ‖AddMonoidAlgebra.coeff p s‖ :=
  sum_subset h fun s _ hs => by rw [notMem_support_iff.1 hs, norm_zero]

theorem l1_nonneg {τ : Type*} (p : MvPolynomial τ ℂ) : 0 ≤ l1 p := sum_nonneg fun _ _ => norm_nonneg _

theorem l1_add {τ : Type*} (p q : MvPolynomial τ ℂ) : l1 (p + q) ≤ l1 p + l1 q := by
  classical
  rw [l1_eq support_add, l1_eq (p := p) (S := p.support ∪ q.support) subset_union_left,
    l1_eq (p := q) (S := p.support ∪ q.support) subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun s _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact norm_add_le _ _

theorem l1_sum {τ ι : Type*} (S : Finset ι) (p : ι → MvPolynomial τ ℂ) :
    l1 (∑ i ∈ S, p i) ≤ ∑ i ∈ S, l1 (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [l1]
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (l1_add _ _).trans (by gcongr)

theorem l1_monomial {τ : Type*} (s : τ →₀ ℕ) (c : ℂ) : l1 (monomial s c) = ‖c‖ := by
  classical
  rw [l1_eq (S := {s}) support_monomial_subset, sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem l1_mul {τ : Type*} (p q : MvPolynomial τ ℂ) : l1 (p * q) ≤ l1 p * l1 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, sum_mul_sum]
  refine (l1_sum _ _).trans ?_
  rw [l1, l1, sum_mul_sum]
  refine sum_le_sum fun s _ => (l1_sum _ _).trans (sum_le_sum fun t _ => ?_)
  rw [monomial_mul_monomial, l1_monomial, norm_mul]

theorem l1_pow {τ : Type*} (p : MvPolynomial τ ℂ) (K : ℕ) : l1 (p ^ K) ≤ l1 p ^ K := by
  induction K with
  | zero => rw [pow_zero, pow_zero, ← C_1, ← monomial_zero', l1_monomial, norm_one]
  | succ K ih =>
    rw [pow_succ, pow_succ]
    exact (l1_mul _ _).trans (by gcongr; exact l1_nonneg _)

/-! ### The coefficient of a pure power of maximal degree -/

theorem apply_le_totalDegree {τ : Type*} {p : MvPolynomial τ ℂ} {s : τ →₀ ℕ} (hs : AddMonoidAlgebra.coeff p s ≠ 0)
    (i : τ) : s i ≤ p.totalDegree := by
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 hs))
  by_cases h : i ∈ s.support
  · exact single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.1 h]; exact Nat.zero_le _

theorem coeff_single_mul {τ : Type*} {p q : MvPolynomial τ ℂ} {u v : ℕ} (hp : p.totalDegree ≤ u)
    (hq : q.totalDegree ≤ v) (i : τ) : AddMonoidAlgebra.coeff (p * q) (Finsupp.single i (u + v)) =
      AddMonoidAlgebra.coeff p (Finsupp.single i u) * AddMonoidAlgebra.coeff q (Finsupp.single i v) := by
  classical
  rw [coeff_mul]
  refine sum_eq_single (Finsupp.single i u, Finsupp.single i v) ?_ fun h =>
    absurd (HasAntidiagonal.mem_antidiagonal.2 (Finsupp.single_add i u v).symm) h
  rintro ⟨x, y⟩ hxy hne
  by_contra h
  obtain ⟨hx, hy⟩ := ne_zero_and_ne_zero_of_mul h
  have hsum : x + y = Finsupp.single i (u + v) := HasAntidiagonal.mem_antidiagonal.1 hxy
  have h1 : x i ≤ u := (apply_le_totalDegree hx i).trans hp
  have h2 : y i ≤ v := (apply_le_totalDegree hy i).trans hq
  have h3 : x i + y i = u + v := by
    have := DFunLike.congr_fun hsum i
    simpa using this
  have h4 : ∀ j, j ≠ i → x j = 0 ∧ y j = 0 := fun j hj => by
    have := DFunLike.congr_fun hsum j
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] at this
    omega
  have h5 : x = Finsupp.single i u := Finsupp.ext fun j => by
    by_cases hj : j = i
    · subst hj; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hj]; exact (h4 j hj).1
  have h6 : y = Finsupp.single i v := Finsupp.ext fun j => by
    by_cases hj : j = i
    · subst hj; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hj]; exact (h4 j hj).2
  exact hne (by rw [h5, h6])

theorem coeff_single_pow {τ : Type*} {p : MvPolynomial τ ℂ} {u : ℕ} (hp : p.totalDegree ≤ u)
    (i : τ) (K : ℕ) :
    AddMonoidAlgebra.coeff (p ^ K) (Finsupp.single i (K * u)) = AddMonoidAlgebra.coeff p (Finsupp.single i u) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul, coeff_single_mul ?_ hp, ih]
    exact (totalDegree_pow _ _).trans (by gcongr)

/-! ### The weights -/

theorem weight_le {m K T N β : ℕ} (hKT : K ≤ T) (hTN : T ≤ N) (hmN : m ≤ N) (hβ : β ≤ (T - K)!) :
    m.descFactorial K * ((N - T)! * β) ≤ N ! := by
  rw [← Nat.factorial_mul_descFactorial hTN, ← Nat.descFactorial_mul_descFactorial hKT]
  have h1 := Nat.descFactorial_le K hmN
  have h2 : β ≤ (N - K).descFactorial (T - K) :=
    hβ.trans (by
      rw [← Nat.descFactorial_self]; exact Nat.descFactorial_le _ (by omega))
  calc _ = (N - T)! * (β * m.descFactorial K) := by ring
    _ ≤ _ := by gcongr

theorem tendsto_descFactorial_div (k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Tendsto (fun n : ℕ => 1 - (k : ℝ) * (1 / (n : ℝ))) atTop (𝓝 (1 - k * 0)) :=
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _).const_sub _
    have h2 := h1.mul ih
    rw [mul_zero, sub_zero, one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (by have := (le_max_right k 1).trans hn; omega : n ≠ 0)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub ((le_max_left _ _).trans hn), pow_succ]
    field_simp

theorem tendsto_weight {a d K T : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hKT : K ≤ T) :
    Tendsto (fun m : ℕ => (m.descFactorial K : ℝ) / ((d * m + a - 1).descFactorial T : ℝ)) atTop
      (𝓝 (if T = K then (1 / (d : ℝ)) ^ K else 0)) := by
  let N : ℕ → ℕ := fun m => d * m + a - 1
  have hNm : ∀ m, m ≤ N m := fun m => by
    have := Nat.le_mul_of_pos_left m hd
    simp only [N]; omega
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono hNm tendsto_id
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 := (tendsto_descFactorial_div T).comp hN
  have h2 : Tendsto (fun m : ℕ => (m : ℝ) / (N m : ℝ)) atTop (𝓝 (1 / d)) := by
    have h3 : Tendsto (fun m : ℕ => ((d : ℝ) + ((a - 1 : ℕ) : ℝ) * (1 / (m : ℝ)))⁻¹) atTop
        (𝓝 ((d + ((a - 1 : ℕ) : ℝ) * 0)⁻¹)) :=
      (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _).const_add _).inv₀ (by simpa using hd0)
    rw [mul_zero, add_zero, ← one_div] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have : (N m : ℝ) = d * m + ((a - 1 : ℕ) : ℝ) := by
      simp only [N]; rw [Nat.add_sub_assoc ha]; push_cast; ring
    rw [this]
    field_simp
  have h4 : Tendsto (fun m : ℕ => (1 / (N m : ℝ)) ^ (T - K)) atTop (𝓝 (0 ^ (T - K))) :=
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hN).pow _
  have h5 := (((tendsto_descFactorial_div K).mul (h1.inv₀ one_ne_zero)).mul (h2.pow K)).mul h4
  have h6 : (1 * (1 : ℝ)⁻¹ * (1 / d) ^ K * 0 ^ (T - K)) =
      if T = K then (1 / (d : ℝ)) ^ K else 0 := by
    split_ifs with h
    · simp [h]
    · rw [zero_pow (by omega), mul_zero]
  rw [h6] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop (max T 1)] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by
    exact_mod_cast (by have := (le_max_right T 1).trans hm; omega : m ≠ 0)
  have hN0 : (N m : ℝ) ≠ 0 := by
    exact_mod_cast (by have := (le_max_right T 1).trans hm; have := hNm m; omega : N m ≠ 0)
  have hD : ((N m).descFactorial T : ℝ) ≠ 0 := by
    have h7 : T ≤ N m := ((le_max_left _ _).trans hm).trans (hNm m)
    have := Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 h7)
    exact_mod_cast this
  have h8 : (N m : ℝ) ^ T = (N m : ℝ) ^ K * (N m : ℝ) ^ (T - K) := by
    rw [← pow_add]; congr 1; omega
  simp only [Function.comp]
  change _ = (m.descFactorial K : ℝ) / ((N m).descFactorial T : ℝ)
  rw [h8, div_pow, div_pow, one_pow]
  field_simp

/-! ### The theorem -/

/-- `f = p(x) + R(x₁ + … + x_a, y)`. The variable `σ` of `R` is `none`, and `y_j` is `some j`. -/
def inhomPoly {a b : ℕ} (p : MvPolynomial (Fin a) ℂ) (R : MvPolynomial (Option (Fin b)) ℂ) :
    MvPolynomial (Fin a ⊕ Fin b) ℂ :=
  rename Sum.inl p + aeval (fun o : Option (Fin b) =>
    o.elim (∑ i : Fin a, X (Sum.inl i)) fun j => X (Sum.inr j)) R

/-- The coefficients in `(eq:Bm)`, with the terms of the same `K = |κ|` collected. -/
def inhomθ {b : ℕ} (a d : ℕ) (R : MvPolynomial (Option (Fin b)) ℂ) (m K : ℕ) : ℂ :=
  if K ≤ m then (m.choose K : ℂ) * (∑ s ∈ (R ^ K).support, AddMonoidAlgebra.coeff (R ^ K) s *
    (((d * (m - K) + s none + a - 1)! : ℂ) * yFact s)) / ((d * m + a - 1)! : ℂ) else 0

theorem inhom_expansion {a b d : ℕ} (ha : 1 ≤ a) {p : MvPolynomial (Fin a) ℂ}
    (hp : p.IsHomogeneous d) (R : MvPolynomial (Option (Fin b)) ℂ) (m : ℕ) :
    factorialL _ (inhomPoly p R ^ m) / ((d * m + a - 1)! : ℂ) =
      ∑ q ∈ antidiagonal m, inhomθ a d R m q.1 *
        (factorialL _ (p ^ q.2) / ((d * q.2 + a - 1)! : ℂ)) := by
  have h1 : inhomPoly p R = substR a b R + rename Sum.inl p := add_comm _ _
  rw [h1, (Commute.all _ _).add_pow', map_sum, sum_div]
  refine sum_congr rfl fun q hq => ?_
  have hq' := HasAntidiagonal.mem_antidiagonal.1 hq
  have h2 : m - q.1 = q.2 := by omega
  rw [map_nsmul, mul_comm (substR a b R ^ q.1), ← map_pow, ← map_pow,
    factorialL_mul_substR ha (hp.pow q.2), inhomθ, ite_eq_left (by omega), h2, nsmul_eq_mul]
  ring

/-- `(T, N)` for a monomial `s` of `R^K`. -/
theorem degree_facts {b e K : ℕ} {R : MvPolynomial (Option (Fin b)) ℂ} (hR : R.totalDegree ≤ e)
    {s : Option (Fin b) →₀ ℕ} (hs : s ∈ (R ^ K).support) :
    s none + ∑ j, s (some j) ≤ K * e := by
  have h1 := (le_totalDegree hs).trans ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left K hR))
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h1

theorem inhom_weight_eq {a e K m : ℕ} (ha : 1 ≤ a) (hK : K ≤ m) {η β : ℕ} (hη : η ≤ K * e) :
    (m.choose K : ℝ) * ((((e + 1) * (m - K) + η + a - 1)! : ℝ) * β) / (((e + 1) * m + a - 1)! : ℝ) =
      (1 / (K ! : ℝ)) * (β * ((m.descFactorial K : ℝ) /
        (((e + 1) * m + a - 1).descFactorial (K * e + K - η) : ℝ))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hK
  have e1 : (e + 1) * (K + q) = K * e + K + (e + 1) * q := by ring
  have hTN : K * e + K - η ≤ (e + 1) * (K + q) + a - 1 := by omega
  have e2 : (e + 1) * (K + q - K) + η + a - 1 = (e + 1) * (K + q) + a - 1 - (K * e + K - η) := by
    rw [Nat.add_sub_cancel_left]; omega
  have h1 := Nat.factorial_mul_descFactorial hTN
  have h2 : (((e + 1) * (K + q) + a - 1 - (K * e + K - η))! : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have h3 : (((e + 1) * (K + q) + a - 1).descFactorial (K * e + K - η) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 hTN)
  have h4 : (K ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [e2, ← h1, Nat.descFactorial_eq_factorial_mul_choose (K + q) K]
  push_cast
  field_simp

theorem yFact_le {b : ℕ} (s : Option (Fin b) →₀ ℕ) : yFact s ≤ (∑ j, s (some j))! :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)

theorem inhom_weight_le {a e K m : ℕ} (ha : 1 ≤ a) (hK : K ≤ m) {η β r : ℕ} (hη : η + r ≤ K * e)
    (hβ : β ≤ r !) :
    (m.choose K : ℝ) * ((((e + 1) * (m - K) + η + a - 1)! : ℝ) * β) / (((e + 1) * m + a - 1)! : ℝ) ≤
      1 / (K ! : ℝ) := by
  have hmK := hK
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hK
  have e1 : (e + 1) * (K + q) = K * e + K + (e + 1) * q := by ring
  have e3 : (e + 1) * q = e * q + q := by ring
  have e2 : (e + 1) * (K + q - K) + η + a - 1 = (e + 1) * (K + q) + a - 1 - (K * e + K - η) := by
    rw [Nat.add_sub_cancel_left]; omega
  have h1 := weight_le (m := K + q) (K := K) (T := K * e + K - η) (N := (e + 1) * (K + q) + a - 1)
    (β := β) (by omega) (by omega) (by omega) (hβ.trans (Nat.factorial_le (by omega)))
  have h4 : (0 : ℝ) < K ! := by exact_mod_cast Nat.factorial_pos _
  have h5 : (0 : ℝ) < ((e + 1) * (K + q) + a - 1)! := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ h5 h4, one_mul, e2]
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  calc _ = ((K ! * (K + q).choose K * (((e + 1) * (K + q) + a - 1 - (K * e + K - η))! * β) : ℕ) : ℝ)
        := by push_cast; ring
    _ ≤ _ := by exact_mod_cast h1

theorem inhomθ_le {a b e : ℕ} (ha : 1 ≤ a) {R : MvPolynomial (Option (Fin b)) ℂ}
    (hR : R.totalDegree ≤ e) (m K : ℕ) : ‖inhomθ a (e + 1) R m K‖ ≤ l1 R ^ K / K ! := by
  have hpos : 0 ≤ l1 R ^ K / K ! := div_nonneg (pow_nonneg (l1_nonneg _) _) (by positivity)
  rw [inhomθ]
  split_ifs with hK
  · rw [mul_sum, sum_div]
    calc _ ≤ ∑ s ∈ (R ^ K).support, ‖AddMonoidAlgebra.coeff (R ^ K) s‖ * (1 / (K ! : ℝ)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
          have h1 := inhom_weight_le (m := m) ha hK (degree_facts hR hs) (yFact_le s)
          have h2 : (m.choose K : ℂ) * (AddMonoidAlgebra.coeff (R ^ K) s *
              ((((e + 1) * (m - K) + s none + a - 1)! : ℂ) * yFact s)) /
              (((e + 1) * m + a - 1)! : ℂ) = AddMonoidAlgebra.coeff (R ^ K) s *
              (((m.choose K : ℝ) * ((((e + 1) * (m - K) + s none + a - 1)! : ℝ) * (yFact s : ℝ)) /
              (((e + 1) * m + a - 1)! : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          gcongr
      _ = l1 (R ^ K) * (1 / (K ! : ℝ)) := by rw [← sum_mul]; rfl
      _ ≤ _ := by
          rw [mul_one_div]; gcongr; exact l1_pow _ _
  · rwa [norm_zero]

theorem tendsto_inhomθ {a b e : ℕ} (ha : 1 ≤ a) {R : MvPolynomial (Option (Fin b)) ℂ}
    (hR : R.totalDegree ≤ e) (K : ℕ) :
    Tendsto (fun m => inhomθ a (e + 1) R m K) atTop (𝓝
      ((AddMonoidAlgebra.coeff R (Finsupp.single none e) / ((e + 1 : ℕ) : ℂ)) ^ K / K !)) := by
  have hlim : Tendsto (fun m : ℕ => ∑ s ∈ (R ^ K).support, AddMonoidAlgebra.coeff (R ^ K) s *
      (((1 / (K ! : ℝ)) * (yFact s * ((m.descFactorial K : ℝ) /
        (((e + 1) * m + a - 1).descFactorial (K * e + K - s none) : ℝ))) : ℝ) : ℂ)) atTop
      (𝓝 (∑ s ∈ (R ^ K).support, AddMonoidAlgebra.coeff (R ^ K) s *
        (((1 / (K ! : ℝ)) * (yFact s * (if K * e + K - s none = K then
          (1 / ((e + 1 : ℕ) : ℝ)) ^ K else 0)) : ℝ) : ℂ))) := by
    refine tendsto_finsetSum _ fun s hs => Tendsto.const_mul _ ?_
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    refine ((tendsto_weight ha (Nat.succ_pos e) ?_).const_mul _).const_mul _
    have := degree_facts hR hs
    omega
  have hval : (∑ s ∈ (R ^ K).support, AddMonoidAlgebra.coeff (R ^ K) s *
        (((1 / (K ! : ℝ)) * (yFact s * (if K * e + K - s none = K then
          (1 / ((e + 1 : ℕ) : ℝ)) ^ K else 0)) : ℝ) : ℂ)) =
      (AddMonoidAlgebra.coeff R (Finsupp.single none e) / ((e + 1 : ℕ) : ℂ)) ^ K / K ! := by
    rw [sum_eq_single (Finsupp.single none (K * e))]
    · rw [coeff_single_pow hR]
      have h1 : yFact (Finsupp.single (none : Option (Fin b)) (K * e)) = 1 := by simp [yFact]
      rw [h1, Finsupp.single_eq_same, ite_eq_left (by omega), div_pow]
      push_cast
      rw [div_pow]
      ring
    · intro s hs hne
      have h1 := degree_facts hR hs
      rw [ite_eq_right, mul_zero, mul_zero, Complex.ofReal_zero, mul_zero]
      intro h2
      have h3 : s none = K * e := by omega
      have h4 : ∀ j, s (some j) = 0 := fun j => by
        have := single_le_sum (f := fun j => s (some j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
        omega
      refine hne (Finsupp.ext fun o => ?_)
      cases o with
      | none => rw [Finsupp.single_eq_same, h3]
      | some j => rw [h4, Finsupp.single_eq_of_ne (by simp)]
    · intro h
      rw [notMem_support_iff.1 h, zero_mul]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop K] with m hm
  rw [inhomθ, ite_eq_left hm, mul_sum, sum_div]
  refine sum_congr rfl fun s hs => ?_
  rw [← inhom_weight_eq ha hm ((Nat.le_add_right _ _).trans (degree_facts hR hs))]
  push_cast; ring

/-- `L(p^m)/(dm+a-1)!` is `dm+a` times a moment of polynomials on a cube. -/
theorem exists_polyMoment {a d : ℕ} (ha : 1 ≤ a) {p : MvPolynomial (Fin a) ℂ}
    (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) :
    ∃ (N : ℕ) (F H : MvPolynomial (Fin N) ℂ), F ≠ 0 ∧ ∀ m,
      factorialL _ (p ^ m) / ((d * m + a - 1)! : ℂ) =
        (d * m + a : ℕ) * polyMoment (r := 1) (n := fun _ => N) (fun _ => F) (fun _ => H) m := by
  let E := Fintype.equivFin (Σ _ : Fin 1, Fin a)
  let p' := rename (oneBlock a) p
  refine ⟨_, rename E (stick p'), rename E stickJ, ?_, fun m => ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective _ E.injective)).2 ((map_ne_zero_iff _
      stick_injective).2 ((map_ne_zero_iff _ (rename_injective _ (oneBlock a).injective)).2 hp0))
  · have h1 : polyMoment (r := 1) (n := fun _ => _) (fun _ => rename E (stick p'))
        (fun _ => rename E stickJ) m = cubeInt (stick (p' ^ m) * stickJ) := by
      rw [← cubeInt_rename E, polyMoment, univ_unique, sum_singleton]
      congr 1
      ext x
      simp only [evR, map_mul, map_pow]
    have h2 := factorialL_eq ((isBlockHomogeneous_oneBlock hp).pow m)
    rw [← map_pow, factorialL_rename, Fintype.prod_unique, map_pow (rename (oneBlock a))] at h2
    rw [h1, h2]
    have h3 : (m • fun _ : Fin 1 => d) default + a = (d * m + a - 1) + 1 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]; omega
    have h4 : d * m + a - 1 + 1 = d * m + a := by omega
    have h5 : ((d * m + a - 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [h3, Nat.factorial_succ, h4, Nat.cast_mul]
    field_simp
    rfl

/-- **Paper, `thm:inhom`.** Let `f = p(x) + R(x₁ + … + x_a, y)` with `a ≥ 1`, `p ≠ 0` homogeneous of
degree `d ≥ 1` and `deg R < d`. Then `limsup |L(f^m)/(dm+a-1)!|^{1/m}` is equal to
`limsup |L(p^m)/(dm+a-1)!|^{1/m}` and positive, and `L(f^m) ≠ 0` for infinitely many `m`. -/
theorem theorem_inhom (hG : PolyGrowth) {a b d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (p : MvPolynomial (Fin a) ℂ) (hp : p.IsHomogeneous d) (hp0 : p ≠ 0)
    (R : MvPolynomial (Option (Fin b)) ℂ) (hR : R.totalDegree < d) :
    (limsupRoot (fun m => factorialL _ (inhomPoly p R ^ m) / ((d * m + a - 1)! : ℂ)) =
      limsupRoot fun m => factorialL _ (p ^ m) / ((d * m + a - 1)! : ℂ)) ∧
    0 < limsupRoot (fun m => factorialL _ (p ^ m) / ((d * m + a - 1)! : ℂ)) ∧
    {m : ℕ | factorialL _ (inhomPoly p R ^ m) ≠ 0}.Infinite := by
  obtain ⟨N, F, H, hF, hFH⟩ := exists_polyMoment ha hp hp0
  obtain ⟨C, r, hC, hr, hb⟩ := polyMoment_bound (r := 1) (n := fun _ => N) (fun _ => F) (fun _ => H)
  set u := polyMoment (r := 1) (n := fun _ => N) (fun _ => F) (fun _ => H)
  set A : ℕ → ℂ := fun m => factorialL _ (p ^ m) / ((d * m + a - 1)! : ℂ) with hA
  have hAu : ∀ m, A m = (d * m + a : ℕ) * u m := hFH
  have hAb : ∀ m, ‖A m‖ ≤ ((d + a : ℕ) * C) * (2 * r) ^ m := by
    intro m
    rw [hAu, norm_mul, Complex.norm_natCast, mul_pow]
    have h1 : ((d * m + a : ℕ) : ℝ) ≤ (d + a : ℕ) * 2 ^ m := by
      have h2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have h3 : d * m + a ≤ (d + a) * 2 ^ m := by nlinarith
      exact_mod_cast h3
    calc _ ≤ ((d + a : ℕ) * 2 ^ m : ℝ) * (C * r ^ m) := by gcongr; exact hb m
      _ = _ := by ring
  have hpos : 0 < limsupRoot A := by
    have h1 : 0 < limsupRoot u := by
      refine theorem_poly_ii hG _ _ (fun _ => hF) ⟨0, fun h0 => ?_⟩
      have h2 := hAu 0
      change A 0 = _ * polyMoment (r := 1) (n := fun _ => N) (fun _ => F) (fun _ => H) 0 at h2
      rw [h0, mul_zero, hA] at h2
      have h3 := factorialL_monomial (σ := Fin a) 0 1
      rw [monomial_zero', C_1] at h3
      simp only [pow_zero, h3] at h2
      rw [div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · simp at h2
      · exact Nat.factorial_ne_zero _ (by exact_mod_cast h2)
    refine h1.trans_le (le_of_forall_gt_imp_ge_of_dense fun s hs => ?_)
    have hs0 : 0 < s := (limsupRoot_nonneg hAb (by positivity)).trans_lt hs
    obtain ⟨C', -, h⟩ := bound_of_limsupRoot_lt hAb (by positivity) hs
    refine limsupRoot_le (C := C') hs0.le fun m => le_trans ?_ (h m)
    rw [hAu, norm_mul, Complex.norm_natCast]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    exact_mod_cast (by omega : 1 ≤ d * m + a)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hR' : R.totalDegree ≤ e := by omega
  have heq : limsupRoot (fun m => factorialL _ (inhomPoly p R ^ m) / (((e + 1) * m + a - 1)! : ℂ)) =
      limsupRoot A :=
    conv_limsup (l1_nonneg R) (by positivity) (by positivity) hAb (inhomθ_le ha hR')
      (tendsto_inhomθ ha hR') (inhom_expansion ha hp R)
  refine ⟨heq, hpos, fun hfin => ?_⟩
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have h1 := limsupRoot_eventually_zero
    (M := fun m => factorialL _ (inhomPoly p R ^ m) / (((e + 1) * m + a - 1)! : ℂ))
    ⟨M + 1, fun m hm => by
      have h2 : factorialL _ (inhomPoly p R ^ m) = 0 := by
        by_contra hne
        have := hM hne
        omega
      simp only [h2, zero_div]⟩
  rw [heq] at h1
  exact hpos.ne' h1

end SemialgMoments

end
