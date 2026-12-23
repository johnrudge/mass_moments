module

public import SemialgMoments.New.ConseqBase
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Proposition 1: algebraic moment sequences with algebraic generating function

`prop1`: a sequence of algebraic numbers with algebraic generating function is the moment sequence of
a semialgebraic pair iff it is a finite sum `Σ c_α α^m` with `α, c_α ∈ ℚ̄`; the pair can then be taken
zero-dimensional. Corollaries: the Catalan numbers, the central binomial coefficients and `a_m = m`
are not moment sequences of semialgebraic pairs.
-/

open MeasureTheory Set Filter Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The zero-dimensional semialgebraic pair with point masses `c_j` at `α_j`. -/
def pointPair {s : ℕ} (α c : Fin s → ℂ) (hα : ∀ j, α j ∈ KZ.Qbar) (hc : ∀ j, c j ∈ KZ.Qbar) :
    SemialgPair where
  r := s
  N _ := 0
  f j _ := α j
  g j _ := c j
  semialg_f j := semialgFun_iff.2 (nice_point (hα j) (hc j)).sa_f
  semialg_g j := semialgFun_iff.2 (nice_point (hα j) (hc j)).sa_g
  integrable j _ := (nice_point (hα j) (hc j)).int_g.const_mul _

theorem pointPair_moment {s : ℕ} (α c : Fin s → ℂ) (hα : ∀ j, α j ∈ KZ.Qbar)
    (hc : ∀ j, c j ∈ KZ.Qbar) (m : ℕ) :
    (pointPair α c hα hc).moment m = ∑ j, c j * α j ^ m :=
  Finset.sum_congr rfl fun _ _ => (integral_fin_zero _).trans (mul_comm _ _)

/-- The converse part of Proposition 1, for all finite sums (no condition on the generating
function): `Σ c_α α^m` is the moment sequence of a zero-dimensional semialgebraic pair. -/
theorem exists_pair_of_finsum {a : ℕ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ}
    (hS : ∀ α ∈ S, α ∈ KZ.Qbar ∧ c α ∈ KZ.Qbar) (ha : ∀ m, a m = ∑ α ∈ S, c α * α ^ m) :
    ∃ P : SemialgPair, (∀ i, P.N i = 0) ∧ ∀ m, P.moment m = a m := by
  let e := S.equivFin
  refine ⟨pointPair (fun j => (e.symm j : ℂ)) (fun j => c (e.symm j)) (fun j => (hS _ (e.symm j).2).1)
    (fun j => (hS _ (e.symm j).2).2), fun _ => rfl, fun m => ?_⟩
  rw [pointPair_moment, ha, e.symm.sum_comp (fun α : S => c α * (α : ℂ) ^ m),
    Finset.sum_coe_sort S (fun α => c α * α ^ m)]

/-- **Proposition 1.** Let `a_m` be algebraic numbers such that `Σ a_m t^m` is algebraic over `ℂ(t)`.
Then `(a_m)` is the moment sequence of a semialgebraic pair if and only if `a_m = Σ_α c_α α^m`, a
finite sum with `α, c_α ∈ ℚ̄`. -/
theorem prop1 {a : ℕ → ℂ} (ha : ∀ m, a m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk a)) :
    (∃ P : SemialgPair, ∀ m, P.moment m = a m) ↔
      ∃ (S : Finset ℂ) (c : ℂ → ℂ), (∀ α ∈ S, α ∈ KZ.Qbar ∧ c α ∈ KZ.Qbar) ∧
        ∀ m, a m = ∑ α ∈ S, c α * α ^ m :=
  ⟨fun ⟨P, hP⟩ => corollary_catalan ha halg P hP, fun ⟨_, _, hS, h⟩ =>
    let ⟨P, _, hP⟩ := exists_pair_of_finsum hS h; ⟨P, hP⟩⟩

/-- Dimension-zero collapse: moment sequences of semialgebraic pairs (of any dimension) with algebraic
values and algebraic generating function are moment sequences of zero-dimensional pairs. -/
theorem prop1_dim_zero {a : ℕ → ℂ} (ha : ∀ m, a m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk a)) (h : ∃ P : SemialgPair, ∀ m, P.moment m = a m) :
    ∃ P : SemialgPair, (∀ i, P.N i = 0) ∧ ∀ m, P.moment m = a m :=
  let ⟨_, _, hS, h⟩ := (prop1 ha halg).1 h; exists_pair_of_finsum hS h

/-- An algebraic, non-rational generating function with algebraic coefficients is not the generating
function of the moments of a semialgebraic pair. -/
theorem not_moment_of_not_rational {a : ℕ → ℂ} (ha : ∀ m, a m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk a))
    (hrat : ¬ ∃ p q : Polynomial ℂ, q ≠ 0 ∧ (q : PowerSeries ℂ) * PowerSeries.mk a = p) :
    ¬ ∃ P : SemialgPair, ∀ m, P.moment m = a m := fun h =>
  let ⟨_, _, _, h⟩ := (prop1 ha halg).1 h; hrat (rational_of_finsum h)

/-! ## Catalan numbers -/

open PowerSeries in
theorem catalan_eq : (mk fun m => (catalan m : ℂ)) ^ 2 * X + 1 = mk fun m => (catalan m : ℂ) := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℂ)) catalanSeries_sq_mul_X_add_one
  have h1 : PowerSeries.map (Nat.castRingHom ℂ) catalanSeries = mk fun m => (catalan m : ℂ) := by
    ext m; simp
  rw [map_add, map_mul, map_pow, h1, map_one, PowerSeries.map_X] at h
  exact h

open PowerSeries in
theorem catalan_sq : (1 - 2 * X * mk fun m => (catalan m : ℂ)) ^ 2 = 1 - 4 * X := by
  linear_combination 4 * X * catalan_eq

open PowerSeries in
theorem poly_one_sub_four : ((1 - 4 * Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) = 1 - 4 * X := by
  have : ((4 : Polynomial ℂ) : ℂ⟦X⟧) = 4 := map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) 4
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_X, this]

theorem natDegree_one_sub_four : (1 - 4 * Polynomial.X : Polynomial ℂ).natDegree = 1 := by
  rw [show (1 - 4 * Polynomial.X : Polynomial ℂ) = Polynomial.C (-4) * Polynomial.X + Polynomial.C 1 by
    simp only [map_neg, map_ofNat, map_one]; ring]
  exact Polynomial.natDegree_linear (by norm_num)

/-- `1 - 4t` is not a square in `ℂ(t)`. -/
theorem not_sq_one_sub_four {p q : Polynomial ℂ} (hq : q ≠ 0) :
    p ^ 2 ≠ q ^ 2 * (1 - 4 * Polynomial.X) := fun h => by
  have h0 : (1 - 4 * Polynomial.X : Polynomial ℂ) ≠ 0 := fun h => by
    have := natDegree_one_sub_four; rw [h] at this; simp at this
  have := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero _ hq) h0,
    Polynomial.natDegree_pow, natDegree_one_sub_four] at this
  omega

open PowerSeries in
theorem catalan_algebraic : IsAlgebraic (Polynomial ℂ) (mk fun m => (catalan m : ℂ)) := by
  have h4 : IsAlgebraic (Polynomial ℂ) (1 - 2 * X * mk fun m => (catalan m : ℂ)) := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    rw [catalan_sq, ← poly_one_sub_four]; exact PS.alg_coe _
  refine PS.alg_of_X_mul ?_
  have h5 : (X * mk fun m => (catalan m : ℂ)) =
      C (2⁻¹ : ℂ) * (1 - (1 - 2 * X * mk fun m => (catalan m : ℂ))) := by
    have : (C (2⁻¹ : ℂ) : ℂ⟦X⟧) * 2 = 1 := by
      rw [show (2 : ℂ⟦X⟧) = C (2 : ℂ) from (map_ofNat C 2).symm, ← map_mul]; norm_num
    linear_combination (-(X * mk fun m => (catalan m : ℂ))) * this
  rw [h5]; exact (PS.alg_C ℂ _).mul (isAlgebraic_one.sub h4)

open PowerSeries in
theorem catalan_not_rational : ¬ ∃ p q : Polynomial ℂ, q ≠ 0 ∧
    (q : ℂ⟦X⟧) * (mk fun m => (catalan m : ℂ)) = p := by
  rintro ⟨p, q, hq, h⟩
  refine not_sq_one_sub_four (p := q - 2 * Polynomial.X * p) hq (Polynomial.coe_inj.1 ?_)
  have h2 : ((2 : Polynomial ℂ) : ℂ⟦X⟧) = 2 := map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) 2
  rw [Polynomial.coe_pow, Polynomial.coe_mul (q ^ 2), poly_one_sub_four, Polynomial.coe_pow, ← catalan_sq,
    Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, h2, Polynomial.coe_X, ← h]
  ring

/-- The **Catalan numbers** are not the moment sequence of a semialgebraic pair. -/
theorem catalan_not_moment : ¬ ∃ P : SemialgPair, ∀ m, P.moment m = (catalan m : ℂ) :=
  not_moment_of_not_rational (fun _ => natCast_mem _ _) catalan_algebraic catalan_not_rational

/-! ## Central binomial coefficients -/

open PowerSeries in
theorem centralBinom_sq :
    (mk fun m => (Nat.centralBinom m : ℂ)) ^ 2 * (1 - 4 * X) = 1 := by
  set B : ℂ⟦X⟧ := mk fun m => (Nat.centralBinom m : ℂ)
  have h1 : (1 - 4 * X) * d⁄dX B = 2 * B := by
    have h4 : (4 : ℂ⟦X⟧) = C (4 : ℂ) := (map_ofNat C 4).symm
    have h2 : (2 : ℂ⟦X⟧) = C (2 : ℂ) := (map_ofNat C 2).symm
    ext m
    have h3 : ((m : ℂ) + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    rw [sub_mul, one_mul, map_sub, h4, h2, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_derivative]
    rcases m with _ | m
    · simp [B, Nat.centralBinom, Nat.choose] 
    · rw [coeff_succ_X_mul, coeff_derivative]
      simp only [B, coeff_mk]
      push_cast at h3 ⊢
      linear_combination h3
  refine derivative.ext ?_ (by simp [B])
  have h5 : d⁄dX (4 : ℂ⟦X⟧) = 0 := by
    rw [show (4 : ℂ⟦X⟧) = C (4 : ℂ) from (map_ofNat C 4).symm, derivative_C]
  rw [derivative_one, Derivation.leibniz, derivative_pow, map_sub, derivative_one, Derivation.leibniz,
    derivative_X, h5]
  simp only [smul_eq_mul]
  push_cast
  linear_combination 2 * B * h1

open PowerSeries in
theorem centralBinom_algebraic :
    IsAlgebraic (Polynomial ℂ) (mk fun m => (Nat.centralBinom m : ℂ)) := by
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) (PS.alg_of_mul (φ := 1 - 4 * X) ?_ ?_ ?_)
  · intro h; have := congrArg (constantCoeff (R := ℂ)) h; simp at this
  · rw [← poly_one_sub_four]; exact PS.alg_coe _
  · rw [mul_comm, centralBinom_sq]; exact isAlgebraic_one

open PowerSeries in
theorem centralBinom_not_rational : ¬ ∃ p q : Polynomial ℂ, q ≠ 0 ∧
    (q : ℂ⟦X⟧) * (mk fun m => (Nat.centralBinom m : ℂ)) = p := by
  rintro ⟨p, q, hq, h⟩
  have hp : p ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coe_zero] at h
    refine mul_ne_zero (by simpa using hq) (fun h1 => ?_) h
    have := congrArg (constantCoeff (R := ℂ)) h1
    simp at this
  refine not_sq_one_sub_four (p := q) hp (Polynomial.coe_inj.1 ?_)
  rw [Polynomial.coe_mul, poly_one_sub_four, Polynomial.coe_pow, Polynomial.coe_pow, ← h]
  linear_combination (-(q : ℂ⟦X⟧) ^ 2) * centralBinom_sq

/-- The **central binomial coefficients** are not the moment sequence of a semialgebraic pair. -/
theorem centralBinom_not_moment :
    ¬ ∃ P : SemialgPair, ∀ m, P.moment m = (Nat.centralBinom m : ℂ) :=
  not_moment_of_not_rational (fun _ => natCast_mem _ _) centralBinom_algebraic
    centralBinom_not_rational

/-! ## `a_m = m` -/

open PowerSeries in
theorem natCast_algebraic : IsAlgebraic (Polynomial ℂ) (mk fun m => (m : ℂ)) := by
  have h1 : IsAlgebraic (Polynomial ℂ) (mk fun _ => (1 : ℂ)) := by
    refine PS.alg_of_mul (φ := 1 - X) ?_ (isAlgebraic_one.sub (PS.alg_X ℂ)) ?_
    · intro h; have := congrArg (constantCoeff (R := ℂ)) h; simp at this
    · rw [mul_comm, show (mk fun _ => (1 : ℂ)) * (1 - X) = 1 from mk_one_mul_one_sub_eq_one ℂ]; exact isAlgebraic_one
  have h2 : (mk fun m => (m : ℂ)) = X * d⁄dX (mk fun _ => (1 : ℂ)) := by
    ext m
    rcases m with _ | m
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative]; simp
  rw [h2]; exact (PS.alg_X ℂ).mul (PS.alg_derivative h1)

/-- The sequence `a_m = m` (rational generating function with a double pole) is not the moment
sequence of a semialgebraic pair. -/
theorem natCast_not_moment : ¬ ∃ P : SemialgPair, ∀ m, P.moment m = (m : ℂ) := by
  classical
  intro h
  obtain ⟨S, c, -, h⟩ := (prop1 (a := fun m => (m : ℂ)) (fun _ => natCast_mem _ _) natCast_algebraic).1 h
  let q : Polynomial ℂ := ∏ α ∈ S.erase 1, (Polynomial.X - Polynomial.C α)
  have h1 := momL_finsum h ((Polynomial.X - Polynomial.C 1) * q)
  rw [Finset.sum_eq_zero fun α hα => ?_] at h1
  · have h2 : momL (fun m => (m : ℂ)) = (Polynomial.leval 1).comp Polynomial.derivative :=
      (eq_momL fun m => by simp [Polynomial.derivative_X_pow]).symm
    rw [h2, LinearMap.comp_apply, Polynomial.derivative_mul] at h1
    have h3 : q.eval 1 = 0 := by simpa using h1
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h3
    obtain ⟨α, hα, h4⟩ := h3
    refine (Finset.ne_of_mem_erase hα) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h4
    exact (sub_eq_zero.1 h4).symm
  · rw [Polynomial.eval_mul]
    by_cases h3 : α = 1
    · subst h3; simp
    · have : q.eval α = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h3, hα⟩) (by simp)
      rw [this, mul_zero, mul_zero]

end SemialgMoments

end
