module

public import SemialgMoments.MatrixSpec
public import SemialgMoments.R.Pair

/-!
# Moments of traces of powers of polynomial matrices (paper, `thm:matrix`)

`A` is a finite union of polytopes, `F` a `k × k` matrix of complex polynomials, and
`M_m = ∫_A tr(F^m) h`, with `∫_A h ≠ 0`.

* `theorem_matrix_i`: if `M_m = 0` for all large `m`, then `F^k = 0`.
* `theorem_matrix_growth`: if `F^k ≠ 0`, then `limsup |M_m|^{1/m} > 0`.
* `theorem_matrix_ii_const`: if `charpoly F` is constant, then `Σ M_m t^m` is rational.
* `theorem_matrix_ii`: otherwise it is transcendental over `ℂ(t)`.
-/

open MeasureTheory Set Filter OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- `M_m = ∫_A tr(F^m) h dx`. -/
def matMoment {n k : ℕ} (A : Set (Fin n → ℝ)) (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ))
    (h : MvPolynomial (Fin n) ℂ) (m : ℕ) : ℂ :=
  ∫ x in A, evR (Matrix.trace (F ^ m)) x * evR h x

namespace Mat

variable {k n : ℕ}

/-! ## Algebra -/

/-- A monic polynomial in `λ` over `ℂ[x]` is `c(λ) q(λ; x)`, where `q` has no constant root. -/
theorem exists_const_part (d : ℕ) : ∀ p : Polynomial (MvPolynomial (Fin n) ℂ), p.Monic →
    p.natDegree = d → ∃ (c : Polynomial ℂ) (q : Polynomial (MvPolynomial (Fin n) ℂ)),
      c.Monic ∧ q.Monic ∧ p = c.map MvPolynomial.C * q ∧ ∀ a, q.eval (MvPolynomial.C a) ≠ 0 := by
  induction d with
  | zero =>
    intro p hp hd
    obtain rfl := hp.natDegree_eq_zero.1 hd
    exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by simp, fun a => by simp⟩
  | succ d ih =>
    intro p hp hd
    by_cases h : ∃ a, p.eval (MvPolynomial.C a) = 0
    · obtain ⟨a, ha⟩ := h
      obtain ⟨p₁, rfl⟩ := Polynomial.dvd_iff_isRoot.2 ha
      have hX := Polynomial.monic_X_sub_C (MvPolynomial.C a : MvPolynomial (Fin n) ℂ)
      have hp₁ : p₁.Monic := hX.of_mul_monic_left hp
      obtain ⟨c, q, hc, hq, h1, h2⟩ := ih p₁ hp₁ (by
        rw [hX.natDegree_mul hp₁, Polynomial.natDegree_X_sub_C] at hd; omega)
      refine ⟨(Polynomial.X - Polynomial.C a) * c, q, (Polynomial.monic_X_sub_C a).mul hc, hq, ?_, h2⟩
      rw [h1, Polynomial.map_mul, mul_assoc]; simp
    · push Not at h
      exact ⟨1, p, Polynomial.monic_one, hp, by simp, h⟩

/-- If the power sums `Σ_j l_j^m` vanish for all large `m`, then all `l_j` are zero. -/
theorem eq_zero_of_powerSums {l : Fin k → ℂ} {m₀ : ℕ} (h : ∀ m ≥ m₀, ∑ j, l j ^ m = 0) (j₀ : Fin k) :
    l j₀ = 0 := by
  classical
  by_contra hb
  set b := l j₀
  let p : Polynomial ℂ := ∏ a ∈ (Finset.univ.image l).erase b, (Polynomial.X - Polynomial.C a)
  have hpb : p.eval b ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun a ha => ?_
    simpa [sub_eq_zero] using (Finset.ne_of_mem_erase ha).symm
  have hp0 : ∀ j, l j ≠ b → p.eval (l j) = 0 := fun j hj => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2
      ⟨hj, Finset.mem_image_of_mem l (Finset.mem_univ j)⟩) (by simp)
  have h1 : ∑ j, l j ^ m₀ * p.eval (l j) = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 : ∀ j, l j ^ m₀ * (p.coeff i * l j ^ i) = p.coeff i * l j ^ (m₀ + i) := fun j => by ring
    simp_rw [h2]
    rw [← Finset.mul_sum, h _ (Nat.le_add_right _ _), mul_zero]
  have h3 : ∀ j, l j ^ m₀ * p.eval (l j) = if l j = b then b ^ m₀ * p.eval b else 0 := fun j => by
    split_ifs with hj
    · rw [hj]
    · rw [hp0 j hj, mul_zero]
  simp_rw [h3] at h1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
  have h4 : (Finset.univ.filter fun j => l j = b).card ≠ 0 :=
    Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, rfl⟩)
  exact mul_ne_zero (by exact_mod_cast h4) (mul_ne_zero (pow_ne_zero _ hb) hpb) h1

/-- A finite sum of geometric series is rational. -/
theorem rational_powerSums (l : Fin k → ℂ) (M : ℂ) : ∃ p q : Polynomial ℂ, q ≠ 0 ∧
    (q : PowerSeries ℂ) * PowerSeries.mk (fun m => M * ∑ j, l j ^ m) = p := by
  classical
  have h1 : ∀ a : ℂ, ((1 - Polynomial.C a * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) *
      PowerSeries.mk (fun m => a ^ m) = 1 := by
    intro a
    ext m
    rcases m with _ | m
    · simp [sub_mul]
    · simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
      simp [pow_succ']
  have h2 : ∀ a : ℂ, (1 - Polynomial.C a * Polynomial.X : Polynomial ℂ) ≠ 0 := fun a h => by
    have := congrArg (Polynomial.eval 0) h; simp at this
  have h3 : ∀ s : Finset (Fin k), ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      (q : PowerSeries ℂ) * PowerSeries.mk (fun m => ∑ j ∈ s, l j ^ m) = p := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 1, one_ne_zero, by ext m; simp⟩
    | insert j s hj ih =>
      obtain ⟨p, q, hq, h⟩ := ih
      refine ⟨q + (1 - Polynomial.C (l j) * Polynomial.X) * p,
        (1 - Polynomial.C (l j) * Polynomial.X) * q, mul_ne_zero (h2 _) hq, ?_⟩
      have h4 : PowerSeries.mk (fun m => ∑ i ∈ insert j s, l i ^ m) =
          PowerSeries.mk (fun m => l j ^ m) + PowerSeries.mk (fun m => ∑ i ∈ s, l i ^ m) := by
        ext m; simp [Finset.sum_insert hj]
      rw [h4, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_mul, ← h]
      linear_combination (q : PowerSeries ℂ) * h1 (l j)
  obtain ⟨p, q, hq, h⟩ := h3 Finset.univ
  refine ⟨Polynomial.C M * p, q, hq, ?_⟩
  have h4 : PowerSeries.mk (fun m => M * ∑ j, l j ^ m) =
      PowerSeries.C M * PowerSeries.mk (fun m => ∑ j, l j ^ m) := by
    ext m; simp
  rw [h4, Polynomial.coe_mul, Polynomial.coe_C, ← h]; ring

/-! ## Constant characteristic polynomial -/

theorem matMoment_const (A : Set (Fin n → ℝ)) {F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)}
    (h : MvPolynomial (Fin n) ℂ) {χ : Polynomial ℂ} (hF : F.charpoly = χ.map MvPolynomial.C) :
    ∃ l : Fin k → ℂ, χ = ∏ j, (Polynomial.X - Polynomial.C (l j)) ∧
      ∀ m, matMoment A F h m = (∫ x in A, evR h x) * ∑ j, l j ^ m := by
  have h1 : ∀ x, (evM F x).charpoly = χ := fun x => by
    rw [charpoly_evM, hF, Polynomial.map_map]
    have : (evH x).comp MvPolynomial.C = RingHom.id ℂ := by ext z; simp [evH]
    rw [this, Polynomial.map_id]
  obtain ⟨l, hl⟩ := exists_eig (evM F 0)
  rw [h1] at hl
  refine ⟨l, hl, fun m => ?_⟩
  rw [matMoment, mul_comm, ← integral_const_mul]
  congr 1; ext x
  rw [evR_trace_pow, trace_pow_eq_sum _ ((h1 x).trans hl)]

/-! ## Pull-back to cubes -/

theorem exists_cubes {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A) :
    ∃ (r : ℕ) (ψ : Fin r → Fin n → MvPolynomial (Fin n) ℝ) (J : Fin r → MvPolynomial (Fin n) ℂ),
      (∀ i, Function.Injective (pull (ψ i))) ∧
      ∀ (h : MvPolynomial (Fin n) ℂ),
        ∫ x in A, evR h x = ∑ i, ∫ x in Icc (0 : Fin n → ℝ) 1, evR (pull (ψ i) h * J i) x ∧
        ∀ (k : ℕ) (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)) (m : ℕ),
          matMoment A F h m = cubeMom (fun i => F.map (pull (ψ i)))
            (fun i => pull (ψ i) h * J i) m := by
  obtain ⟨-, k, V, -, hA⟩ := hA
  obtain ⟨r, ψ, J, hinj, hint⟩ := polytope_pullback V hA
  refine ⟨r, ψ, J, hinj, fun h => ⟨?_, fun k F m => ?_⟩⟩
  · have := hint 1 h 0
    simp only [pow_zero, one_mul, polyMoment] at this
    exact this
  · have := hint (F ^ m).trace h 1
    simp only [pow_one, polyMoment] at this
    rw [matMoment, this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ((F.map (pull (ψ i))) ^ m).trace = pull (ψ i) (F ^ m).trace := by
      rw [AddMonoidHom.map_trace]
      exact congrArg Matrix.trace (Matrix.map_pow (f := (pull (ψ i)).toRingHom) F m).symm
    simp only [h1, evR, map_mul]

end Mat

open Mat

/-! ## The theorem -/

section

variable {n k : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
  {h : MvPolynomial (Fin n) ℂ} (hh : ∫ x in A, evR h x ≠ 0)
  (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ))

/-- **Theorem (ii)**, first part: if the characteristic polynomial of `F` does not depend on `x`, then
`Σ_m M_m t^m` is rational. -/
theorem theorem_matrix_ii_const (A : Set (Fin n → ℝ)) (h : MvPolynomial (Fin n) ℂ)
    (hF : ∃ χ : Polynomial ℂ, F.charpoly = χ.map MvPolynomial.C) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      (q : PowerSeries ℂ) * PowerSeries.mk (matMoment A F h) = p := by
  obtain ⟨χ, hF⟩ := hF
  obtain ⟨l, -, hl⟩ := matMoment_const A h hF
  rw [funext hl]
  exact rational_powerSums l _

include hA hh

/-- **Theorem (ii)**, second part: if the characteristic polynomial of `F` depends on `x`, then
`Σ_m M_m t^m` is transcendental over `ℂ(t)`. -/
theorem theorem_matrix_ii (hF : ¬ ∃ χ : Polynomial ℂ, F.charpoly = χ.map MvPolynomial.C) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk (matMoment A F h)) := by
  intro halg
  obtain ⟨c, q, hc, hq, h1, h2⟩ := exists_const_part _ F.charpoly F.charpoly_monic rfl
  obtain ⟨r, ψ, J, hinj, hint⟩ := exists_cubes hA
  obtain ⟨hM, hmom⟩ := hint h
  rw [funext (hmom k F)] at halg
  have h3 := spec_case (fun i => F.map (pull (ψ i))) (fun i => pull (ψ i) h * J i) (c := c)
    (fun i => q.map (pull (ψ i) : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ))
    (fun i => by
      have h4 := Matrix.charpoly_map F
        (pull (ψ i) : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ)
      refine h4.trans ?_
      rw [h1, Polynomial.map_mul, Polynomial.map_map]
      congr 2
      refine RingHom.ext fun z => ?_
      exact (pull (ψ i)).commutes z)
    (fun i a h0 => by
      have h4 := Polynomial.eval_map_apply (p := q)
        (f := (pull (ψ i) : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ)) (MvPolynomial.C a)
      have h5 : (pull (ψ i) : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ)
          (MvPolynomial.C a) = MvPolynomial.C a := (pull (ψ i)).commutes a
      rw [h5, h0] at h4
      exact h2 a (hinj i (h4.symm.trans (map_zero (pull (ψ i))).symm)))
    (by rw [← hM]; exact hh) halg
  have h4 : F.charpoly.natDegree = k := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [h1, (hc.map _).natDegree_mul hq, hc.natDegree_map] at h4
  have h5 : q = 1 := hq.natDegree_eq_zero.1 (by omega)
  exact hF ⟨c, by rw [h1, h5, mul_one]⟩

/-- **Theorem (i)**: if `M_m = 0` for all large `m`, then `F` is nilpotent: `F^k = 0`. -/
theorem theorem_matrix_i (h0 : ∃ m₀, ∀ m ≥ m₀, matMoment A F h m = 0) : F ^ k = 0 := by
  obtain ⟨m₀, h0⟩ := h0
  have halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk (matMoment A F h)) := by
    have h1 : PowerSeries.mk (matMoment A F h) =
        algebraMap (Polynomial ℂ) (PowerSeries ℂ) (PowerSeries.trunc m₀
          (PowerSeries.mk (matMoment A F h))) := by
      ext m
      rw [PowerSeries.algebraMap_apply']
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, Polynomial.coeff_coe,
        PowerSeries.coeff_trunc, Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs with hm
      · rfl
      · exact h0 m (not_lt.1 hm)
    rw [h1]; exact isAlgebraic_algebraMap _
  by_cases hF : ∃ χ : Polynomial ℂ, F.charpoly = χ.map MvPolynomial.C
  · obtain ⟨χ, hF⟩ := hF
    obtain ⟨l, hχ, hl⟩ := matMoment_const A h hF
    have h1 := eq_zero_of_powerSums (l := l) (m₀ := m₀) fun m hm =>
      (mul_eq_zero.1 ((hl m).symm.trans (h0 m hm))).resolve_left hh
    have h2 := F.aeval_self_charpoly
    rw [hF, hχ] at h2
    simpa [h1] using h2
  · exact absurd halg (theorem_matrix_ii hA hh F hF)

/-- **Theorem (i)**, growth: if `F` is not nilpotent, then `limsup |M_m|^{1/m} > 0`. -/
theorem theorem_matrix_growth (hF : F ^ k ≠ 0) : 0 < limsupRoot (matMoment A F h) := by
  classical
  obtain ⟨r, ψ, J, -, hint⟩ := exists_cubes hA
  obtain ⟨-, hmom⟩ := hint h
  set G := fun i => F.map (pull (ψ i)) with hG
  set H := fun i => pull (ψ i) h * J i with hH
  choose l hl hlF using fun i => exists_sa_eig (S := univ) (evM (G i)) fun a b => sa_evR_real _
  have hlm := fun i j => SemialgMoments.R.measurable_of_sa (hl i j)
  let P : SemialgPairR :=
    { r := r * k
      N := fun _ => n
      f := fun p x => l (finProdFinEquiv.symm p).1 x (finProdFinEquiv.symm p).2
      g := fun p => cubeDens (H (finProdFinEquiv.symm p).1)
      semialg_f := fun _ => semialgFunR_iff.2 (hl _ _)
      semialg_g := fun _ => semialgFunR_iff.2 (sa_cubeDens (sa_evR_real _))
      integrable := fun _ m => integrable_eig (hlm _) (hlF _) _ _ m }
  have hP : P.moment = matMoment A F h := by
    funext m
    rw [hmom k F m]
    change ∑ p : Fin (r * k), ∫ x, l (finProdFinEquiv.symm p).1 x (finProdFinEquiv.symm p).2 ^ m *
      cubeDens (H (finProdFinEquiv.symm p).1) x = _
    rw [Equiv.sum_comp finProdFinEquiv.symm fun p : Fin r × Fin k =>
      ∫ x, l p.1 x p.2 ^ m * cubeDens (H p.1) x, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => sum_eig (hlm i) (hlF i) (H i) m
  obtain ⟨C, R, hR, hb⟩ := P.moment_bound
  rw [← hP]
  refine (limsupRoot_nonneg hb hR).lt_of_ne fun h0 => hF ?_
  have h1 := (theorem_growth_real P).1 h0.symm
  rw [hP] at h1
  exact theorem_matrix_i hA hh F h1

end

end SemialgMoments

end
