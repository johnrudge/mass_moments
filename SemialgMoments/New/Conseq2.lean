module

public import SemialgMoments.New.LaurentCT
public import SemialgMoments.New.LaurentRoots
public import SemialgMoments.New.Conseq1

/-!
# Proposition 2: constant terms of powers of a Laurent polynomial

For a Laurent polynomial `P ∈ ℂ[z, z⁻¹]` with both positive and negative powers, the generating
function `Σ_m CT(P^m) t^m` is algebraic (`prop2`) but not rational; hence, if the coefficients of
`P` are algebraic numbers, `(CT(P^m))_m` is not the moment sequence of a semialgebraic pair
(`prop2_not_moment`).

The proof: write `P = z^{-r} A(z)` and factor `z^r - t A(z) = U(z) V(z)` over `ℂ⟦t⟧`
(`LaurentFactor`); `v = V(0)` satisfies `(Σ CT(P^{m+1}) t^m) v = -v'` (`LaurentCT`) and
`U(0) v = -A(0) t`, with `U(0)` algebraic (`LaurentRoots`). If the generating function were rational,
some `Q(P)`, `Q ≠ 0`, would have `CT(Q(P)^m) = 0` for `m ≥ 1`; then `v = 1` for `Q(P)`, i.e.
`U(0) = -A(0) t`, contradicting the integrality of the roots over `ℂ[t⁻¹]`.
-/

open Problem26
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.Laurent

open PowerSeries LaurentPolynomial

local notation "L" => LaurentPolynomial ℂ

/-- The sequence of constant terms `CT(P^m)`. -/
def ctSeq (P : L) (m : ℕ) : ℂ := (P ^ m).coeff 0

theorem coeff_zero_kernel (r : ℕ) (A : Polynomial ℂ) (U V : Polynomial ℂ⟦X⟧) (hr : 1 ≤ r)
    (hF : kernelPoly r A = U * V) : U.coeff 0 * V.coeff 0 = -(X * PowerSeries.C (A.coeff 0)) := by
  rw [← Polynomial.mul_coeff_zero, ← hF, kernelPoly_coeff]
  simp [show (0 : ℕ) ≠ r by omega]

theorem eq_C_of_derivative_eq_zero {f : ℂ⟦X⟧} (h : d⁄dX f = 0) : f = PowerSeries.C (constantCoeff f) := by
  ext n
  rcases n with _ | n
  · simp
  · have h1 := congrArg (coeff n) h
    rw [coeff_derivative, map_zero] at h1
    simp only [PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (by exact_mod_cast Nat.succ_ne_zero n)

theorem mk_ctSeq (P : L) : mk (ctSeq P) = 1 + X * mk (fun m => ctSeq P (m + 1)) := by
  ext n
  rcases n with _ | n
  · simp [ctSeq, ← T_zero]
  · simp [coeff_succ_X_mul]

/-- The core: for `P = z^{-r} A(z)` with `r ≥ 1`, `A(0) ≠ 0`, `deg A > r`, the generating
function of `CT(P^m)` is algebraic, and the `CT(P^{m+1})` do not all vanish. -/
theorem core (r : ℕ) (A : Polynomial ℂ) (hr : 1 ≤ r) (h0 : A.coeff 0 ≠ 0) (hd : r < A.natDegree) :
    IsAlgebraic (Polynomial ℂ) (PowerSeries.mk (ctSeq (T (-(r : ℤ)) * Polynomial.toLaurent A))) ∧
      ¬ ∀ m, ctSeq (T (-(r : ℤ)) * Polynomial.toLaurent A) (m + 1) = 0 := by
  obtain ⟨U, V, hU, hUd, hUc, hF, hV⟩ := exists_factor r A
  have hid := ct_identity r A U V hU hUd hUc hF hV
  have huv := coeff_zero_kernel r A U V hr hF
  have hv0 : constantCoeff (V.coeff 0) = 1 := by
    have := congrArg (fun p => p.coeff 0) hV
    simpa [Polynomial.coeff_map] using this
  have hvne : V.coeff 0 ≠ 0 := fun h => by rw [h, map_zero] at hv0; exact zero_ne_one hv0
  constructor
  · have hu := coeff_zero_isAlgebraic hU ⟨V, hF⟩
    have hune : U.coeff 0 ≠ 0 := by
      intro h
      rw [h, zero_mul] at huv
      have := congrArg (coeff 1) huv
      simp at this
      exact h0 this
    have hpoly : IsAlgebraic (Polynomial ℂ) (-(X * PowerSeries.C (A.coeff 0)) : ℂ⟦X⟧) := by
      have := PS.alg_coe (-(Polynomial.X * Polynomial.C (A.coeff 0)))
      rwa [Polynomial.coe_neg, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C] at this
    have hvalg : IsAlgebraic (Polynomial ℂ) (V.coeff 0) := PS.alg_of_mul hune hu (huv ▸ hpoly)
    have hH : IsAlgebraic (Polynomial ℂ)
        (PowerSeries.mk fun m => ((T (-(r : ℤ)) * Polynomial.toLaurent A) ^ (m + 1)).coeff 0) := by
      refine PS.alg_of_mul hvne hvalg ?_
      rw [mul_comm, hid]
      exact (PS.alg_derivative hvalg).neg
    rw [mk_ctSeq]
    exact isAlgebraic_one.add ((PS.alg_X ℂ).mul hH)
  · intro hall
    have h1 : (PowerSeries.mk fun m => ((T (-(r : ℤ)) * Polynomial.toLaurent A) ^ (m + 1)).coeff 0) = 0 := by
      ext m; simpa [ctSeq] using hall m
    rw [h1, zero_mul, zero_eq_neg] at hid
    have h2 := eq_C_of_derivative_eq_zero hid
    rw [hv0, map_one] at h2
    rw [h2, mul_one] at huv
    refine coeff_zero_ne hd hU ⟨V, hF⟩ (neg_ne_zero.2 h0) ?_
    rw [huv, map_neg]; ring

/-- The homogenisation of `Q` at `P = z^{-r} A(z)`. -/
def homog (r : ℕ) (A Q : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (Q.natDegree + 1),
    Polynomial.C (Q.coeff j) * Polynomial.X ^ ((Q.natDegree - j) * r) * A ^ j

theorem aeval_eq_homog (r : ℕ) (A Q : Polynomial ℂ) :
    Polynomial.aeval (T (-(r : ℤ)) * Polynomial.toLaurent A) Q =
      T (-((Q.natDegree * r : ℕ) : ℤ)) * Polynomial.toLaurent (homog r A Q) := by
  rw [Polynomial.aeval_eq_sum_range, homog, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ Q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hT : (T (-(r : ℤ)) : L) ^ j = T (-((Q.natDegree * r : ℕ) : ℤ)) *
      T (((Q.natDegree - j) * r : ℕ) : ℤ) := by
    rw [T_pow, ← T_add]; congr 1; push_cast [Nat.cast_sub hj]; ring
  rw [map_mul, map_mul, Polynomial.toLaurent_X_pow, map_pow, Polynomial.toLaurent_C, LaurentPolynomial.smul_eq_C_mul,
    mul_pow, hT]
  ring

theorem homog_coeff_zero (r : ℕ) (hr : 1 ≤ r) (A Q : Polynomial ℂ) :
    (homog r A Q).coeff 0 = Q.leadingCoeff * A.coeff 0 ^ Q.natDegree := by
  rw [Polynomial.coeff_zero_eq_eval_zero, homog, Polynomial.eval_finsetSum,
    Finset.sum_eq_single Q.natDegree]
  · simp [Polynomial.coeff_zero_eq_eval_zero]
  · intro j hj hne
    have : (Q.natDegree - j) * r ≠ 0 :=
      Nat.mul_ne_zero (by have := Finset.mem_range.1 hj; omega) (by omega)
    simp [zero_pow this]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

theorem homog_natDegree (r : ℕ) (A Q : Polynomial ℂ) (hQ : Q ≠ 0) (hd : r < A.natDegree) :
    Q.natDegree * A.natDegree ≤ (homog r A Q).natDegree := by
  set d := Q.natDegree
  set D := A.natDegree
  have hc : (homog r A Q).coeff (d * D) = Q.leadingCoeff * A.leadingCoeff ^ d := by
    rw [homog, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · rw [Nat.sub_self, zero_mul, pow_zero, mul_one, Polynomial.coeff_C_mul,
        show d * D = d * A.natDegree from rfl, Polynomial.coeff_pow_mul_natDegree]; rfl
    · intro j hj hne
      have hj : j < d := by have := Finset.mem_range.1 hj; omega
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      calc _ ≤ (Polynomial.C (Q.coeff j) * Polynomial.X ^ ((d - j) * r)).natDegree +
              (A ^ j).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (d - j) * r + j * D := by
            gcongr
            · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (Polynomial.natDegree_X_pow_le _)
            · exact Polynomial.natDegree_pow_le
        _ < (d - j) * D + j * D := by
            have := Nat.mul_lt_mul_of_pos_left hd (show 0 < d - j by omega); omega
        _ = d * D := by rw [← add_mul, Nat.sub_add_cancel hj.le]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h
  have hA : A ≠ 0 := fun h => by
    have : D = 0 := by simp [D, h]
    omega
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [hc]
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hQ)
    (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 hA))

/-- The functional `p ↦ CT(p(P))` is the moment functional of `CT(P^m)`. -/
theorem momL_ctSeq (P : L) (p : Polynomial ℂ) :
    momL (ctSeq P) p = (Polynomial.aeval P p).coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, momL_C_mul_X_pow, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X, ← LaurentPolynomial.C_eq_algebraMap, ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul]
    rfl

/-- For `P = z^{-r} A(z)` as in `core`, the generating function of `CT(P^m)` is not rational. -/
theorem core_not_rational (r : ℕ) (A : Polynomial ℂ) (hr : 1 ≤ r) (h0 : A.coeff 0 ≠ 0)
    (hd : r < A.natDegree) :
    ¬ ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      (q : ℂ⟦X⟧) * PowerSeries.mk (ctSeq (T (-(r : ℤ)) * Polynomial.toLaurent A)) = p := by
  intro h
  set P : L := T (-(r : ℤ)) * Polynomial.toLaurent A
  obtain ⟨Q, hQ, hQa⟩ := exists_annihilator h
  by_cases hd0 : Q.natDegree = 0
  · have h1 := hQa 1
    rw [one_mul, momL_ctSeq, Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.aeval_C,
      ← LaurentPolynomial.C_eq_algebraMap] at h1
    simp only [LaurentPolynomial.C_apply, ↓reduceIte] at h1
    exact hQ (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h1, map_zero])
  · refine (core (Q.natDegree * r) (homog r A Q) (Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero hd0 (by omega))) ?_ ?_).2 fun m => ?_
    · rw [homog_coeff_zero r hr]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hQ) (pow_ne_zero _ h0)
    · refine lt_of_lt_of_le ?_ (homog_natDegree r A Q hQ hd)
      exact Nat.mul_lt_mul_of_pos_left hd (Nat.pos_of_ne_zero hd0)
    · rw [ctSeq, ← aeval_eq_homog, ← map_pow, ← momL_ctSeq, pow_succ]
      exact hQa _

/-- Every nonzero Laurent polynomial is `z^s A(z)` with `A(0) ≠ 0`. -/
theorem exists_shift (P : L) (hP : P ≠ 0) :
    ∃ (s : ℤ) (A : Polynomial ℂ), A.coeff 0 ≠ 0 ∧ P = T s * Polynomial.toLaurent A := by
  obtain ⟨n, f, hf⟩ := exists_T_pow P
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    have := congrArg (· * T (-(n : ℤ))) hf
    simp only [zero_mul, mul_T_assoc, add_neg_cancel, T_zero, mul_one] at this
    exact hP this.symm
  obtain ⟨q, hq, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0
  generalize f.rootMultiplicity 0 = k at hq
  refine ⟨(k : ℤ) - n, q, ?_, ?_⟩
  · rwa [map_zero, sub_zero, Polynomial.X_dvd_iff] at hdvd
  · have h1 : P = P * T n * T (-(n : ℤ)) := by rw [mul_T_assoc]; simp [T_zero]
    rw [h1, ← hf, hq, map_zero, sub_zero, map_mul, Polynomial.toLaurent_X_pow, mul_right_comm,
      ← T_add, sub_eq_add_neg]

theorem coeff_T_mul_toLaurent (s : ℤ) (A : Polynomial ℂ) (n : ℤ)
    (h : (T s * Polynomial.toLaurent A).coeff n ≠ 0) : ∃ k ∈ A.support, (k : ℤ) = n - s := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at h
  have h2 : -s + n ∈ (Polynomial.toLaurent A).coeff.support := Finsupp.mem_support_iff.2 h
  rw [support_coeff_toLaurent, Finset.mem_map] at h2
  obtain ⟨k, hk, hk'⟩ := h2
  exact ⟨k, hk, by rw [Nat.castEmbedding_apply] at hk'; omega⟩

/-- A Laurent polynomial with both negative and positive powers is `z^{-r} A(z)` with
`r ≥ 1`, `A(0) ≠ 0`, `deg A > r`. -/
theorem exists_normal_form (P : L) (hneg : ∃ n < 0, P.coeff n ≠ 0)
    (hpos : ∃ n > 0, P.coeff n ≠ 0) :
    ∃ (r : ℕ) (A : Polynomial ℂ), 1 ≤ r ∧ A.coeff 0 ≠ 0 ∧ r < A.natDegree ∧
      P = T (-(r : ℤ)) * Polynomial.toLaurent A := by
  obtain ⟨n₁, hn₁, h₁⟩ := hneg
  obtain ⟨n₂, hn₂, h₂⟩ := hpos
  have hP : P ≠ 0 := by rintro rfl; exact h₁ rfl
  obtain ⟨s, A, hA0, rfl⟩ := exists_shift P hP
  obtain ⟨k₁, -, hk₁⟩ := coeff_T_mul_toLaurent s A n₁ h₁
  obtain ⟨k₂, hk₂, hk₂'⟩ := coeff_T_mul_toLaurent s A n₂ h₂
  have hk₂d := Polynomial.le_natDegree_of_mem_supp k₂ hk₂
  refine ⟨(-s).toNat, A, by omega, hA0, by omega, ?_⟩
  congr 2; omega

/-- **Proposition 2** (over `ℂ`). For a Laurent polynomial `P` with both positive and negative
powers, the generating function `Σ_m CT(P^m) t^m` is algebraic over `ℂ(t)` but not rational. -/
theorem prop2 (P : L) (hneg : ∃ n < 0, P.coeff n ≠ 0) (hpos : ∃ n > 0, P.coeff n ≠ 0) :
    IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => (P ^ m).coeff 0) ∧
      ¬ ∃ p q : Polynomial ℂ, q ≠ 0 ∧
        (q : ℂ⟦X⟧) * PowerSeries.mk (fun m => (P ^ m).coeff 0) = p := by
  obtain ⟨r, A, hr, h0, hd, rfl⟩ := exists_normal_form P hneg hpos
  exact ⟨(core r A hr h0 hd).1, core_not_rational r A hr h0 hd⟩

theorem coeff_pow_mem {S : Type*} [SetLike S ℂ] [SubsemiringClass S ℂ] (K : S) (P : L)
    (hP : ∀ n, P.coeff n ∈ K) (m : ℕ) (n : ℤ) : (P ^ m).coeff n ∈ K := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, ← T_zero, T_apply]
    split_ifs
    · exact one_mem K
    · exact zero_mem K
  | succ m ih =>
    rw [pow_succ, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    exact sum_mem fun i _ => mul_mem (ih i) (hP _)

/-- **Proposition 2.** If `P` has algebraic coefficients and both positive and negative powers,
`(CT(P^m))_m` is not the moment sequence of a semialgebraic pair. -/
theorem prop2_not_moment (P : L) (hQ : ∀ n, P.coeff n ∈ KZ.Qbar)
    (hneg : ∃ n < 0, P.coeff n ≠ 0) (hpos : ∃ n > 0, P.coeff n ≠ 0) :
    ¬ ∃ S : SemialgPair, ∀ m, S.moment m = (P ^ m).coeff 0 :=
  not_moment_of_not_rational (fun m => coeff_pow_mem KZ.Qbar P hQ m 0) (prop2 P hneg hpos).1
    (prop2 P hneg hpos).2

end SemialgMoments.Laurent
