module

public import SemialgMoments.AlgPoly
public import SemialgMoments.Polytope
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Consequences of Theorem 1.6: basic tools

* `alg_ii_family`, `alg_ii_polytope`: Theorem 1.9 (ii) for finite unions of polytopes (several
  dimensions at once, respectively one polytope union), with an arbitrary polynomial weight.
* `PS`: elementary facts on power series which are algebraic over `k[t]`, `k ⊆ ℂ`; in particular
  `PS.coeff_mem`: the coefficients of a power series which is algebraic over
  `ℚ̄(t)` are algebraic numbers.
-/

open MeasureTheory Set Filter Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Theorem 1.9 (ii) for polytopes -/

/-- **Theorem 1.9 (ii) for families of polytope unions**: for non-constant polynomials `f_i` on
finite unions of polytopes `A_i ⊆ ℝ^{n_i}`, if `M_m = Σ_i ∫_{A_i} f_i^m h_i` is not identically zero,
then `Σ_m M_m t^m` is transcendental over `ℂ(t)`. -/
theorem alg_ii_family {r : ℕ} {n : Fin r → ℕ} {A : ∀ i, Set (Fin (n i) → ℝ)}
    (hA : ∀ i, IsPolytopeUnion (A i)) (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i c, f i ≠ MvPolynomial.C c)
    (hne : ∃ m : ℕ, ∑ i, ∫ x in A i, evR (f i) x ^ m * evR (h i) x ≠ 0) :
    ¬ IsAlgebraic (Polynomial ℂ)
      (PowerSeries.mk fun m => ∑ i, ∫ x in A i, evR (f i) x ^ m * evR (h i) x) := by
  classical
  have key : ∀ i, ∃ (s : ℕ) (f' h' : Fin s → MvPolynomial (Fin (n i)) ℂ),
      (∀ j c, f' j ≠ MvPolynomial.C c) ∧ ∀ m : ℕ, ∫ x in A i, evR (f i) x ^ m * evR (h i) x =
        ∑ j, ∫ x in Icc (0 : Fin (n i) → ℝ) 1, evR (f' j) x ^ m * evR (h' j) x := by
    intro i
    obtain ⟨-, k, V, -, hV⟩ := hA i
    obtain ⟨s, ψ, J, hinj, hint⟩ := polytope_pullback V hV
    refine ⟨s, fun j => pull (ψ j) (f i), fun j => pull (ψ j) (h i) * J j, fun j c hc => ?_,
      fun m => hint _ _ m⟩
    exact hf i c (hinj j (hc.trans ((pull (ψ j)).commutes c).symm))
  choose s f' h' hf' hM using key
  let e : (Σ i, Fin (s i)) ≃ Fin (Fintype.card (Σ i, Fin (s i))) := Fintype.equivFin _
  have hM' : ∀ m : ℕ, ∑ i, ∫ x in A i, evR (f i) x ^ m * evR (h i) x =
      polyMoment (n := fun j => n (e.symm j).1) (fun j => f' (e.symm j).1 (e.symm j).2)
        (fun j => h' (e.symm j).1 (e.symm j).2) m := by
    intro m
    simp_rw [hM]
    rw [polyMoment, e.symm.sum_comp (fun p : Σ i, Fin (s i) =>
      ∫ x in Icc (0 : Fin (n p.1) → ℝ) 1, evR (f' p.1 p.2) x ^ m * evR (h' p.1 p.2) x),
      Fintype.sum_sigma]
  simp_rw [hM'] at hne ⊢
  exact theorem_alg_ii _ _ (fun j => hf' _ _) hne

/-- **Theorem 1.9 (ii) for a polytope union** `A` with a polynomial weight `h`. -/
theorem alg_ii_polytope {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : ∀ c, f ≠ MvPolynomial.C c)
    (hne : ∃ m : ℕ, ∫ x in A, evR f x ^ m * evR h x ≠ 0) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => ∫ x in A, evR f x ^ m * evR h x) := by
  have := alg_ii_family (r := 1) (n := fun _ => n) (fun _ => hA) (fun _ => f) (fun _ => h)
    (fun _ => hf) (by simpa using hne)
  simpa using this

/-! ## Power series which are algebraic over `k[t]` -/

namespace PS

open PowerSeries

variable {k : Type*} [Field k] [Algebra k ℂ]

theorem algebraMap_poly (p : Polynomial k) :
    algebraMap (Polynomial k) ℂ⟦X⟧ p = ((p.map (algebraMap k ℂ) : Polynomial ℂ) : ℂ⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply']
  ext n; simp

theorem algebraMap_poly_injective : Function.Injective (algebraMap (Polynomial k) ℂ⟦X⟧) := by
  intro p q h
  rw [algebraMap_poly, algebraMap_poly, Polynomial.coe_inj] at h
  exact Polynomial.map_injective _ (algebraMap k ℂ).injective h

variable (k) in
theorem alg_X : IsAlgebraic (Polynomial k) (X : ℂ⟦X⟧) := by
  have := isAlgebraic_algebraMap (A := ℂ⟦X⟧) (Polynomial.X : Polynomial k)
  rwa [algebraMap_poly, Polynomial.map_X, Polynomial.coe_X] at this

variable (k) in
theorem alg_C (c : k) : IsAlgebraic (Polynomial k) (C (algebraMap k ℂ c) : ℂ⟦X⟧) := by
  have := isAlgebraic_algebraMap (A := ℂ⟦X⟧) (Polynomial.C c : Polynomial k)
  rwa [algebraMap_poly, Polynomial.map_C, Polynomial.coe_C] at this

theorem alg_coe (p : Polynomial ℂ) : IsAlgebraic (Polynomial ℂ) (p : ℂ⟦X⟧) := by
  have := isAlgebraic_algebraMap (A := ℂ⟦X⟧) p
  rwa [algebraMap_poly, Algebra.algebraMap_self, Polynomial.map_id] at this

/-- Cancellation of an algebraic factor. -/
theorem alg_of_mul {φ ψ : ℂ⟦X⟧} (h0 : φ ≠ 0) (h : IsAlgebraic (Polynomial k) φ)
    (h' : IsAlgebraic (Polynomial k) (φ * ψ)) : IsAlgebraic (Polynomial k) ψ :=
  IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h0) h h'

theorem alg_of_X_mul {ψ : ℂ⟦X⟧} (h' : IsAlgebraic (Polynomial k) (X * ψ)) :
    IsAlgebraic (Polynomial k) ψ := alg_of_mul X_ne_zero (alg_X k) h'

theorem alg_inv {φ : ℂ⟦X⟧} (h0 : constantCoeff φ ≠ 0) (h : IsAlgebraic (Polynomial k) φ) :
    IsAlgebraic (Polynomial k) φ⁻¹ := by
  refine alg_of_mul (φ := φ) (fun h => h0 (by rw [h, map_zero])) h ?_
  rw [PowerSeries.mul_inv_cancel _ h0]; exact isAlgebraic_one

/-- Algebraic over `k[t]` implies algebraic over `ℂ[t]`. -/
theorem alg_extend {φ : ℂ⟦X⟧} (h : IsAlgebraic (Polynomial k) φ) :
    IsAlgebraic (Polynomial ℂ) φ := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.map (Polynomial.mapRingHom (algebraMap k ℂ)), fun h => hP ?_, ?_⟩
  · exact Polynomial.map_injective _ (Polynomial.map_injective _ (algebraMap k ℂ).injective)
      (h.trans (Polynomial.map_zero _).symm)
  · rw [← h0, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext fun p => by simp [algebraMap_poly]

/-- The constant coefficient of a power series which is algebraic over `k[t]` is algebraic over `k`. -/
theorem constantCoeff_alg {φ : ℂ⟦X⟧} (h : IsAlgebraic (Polynomial k) φ) :
    IsAlgebraic k (constantCoeff φ) := by
  obtain ⟨P, hP, h0⟩ := h
  -- divide the relation by a power of `t`
  obtain ⟨e, P', hP', rfl⟩ : ∃ (e : ℕ) (P' : Polynomial (Polynomial k)),
      ¬ (Polynomial.C Polynomial.X ∣ P') ∧ P = Polynomial.C Polynomial.X ^ e * P' := by
    have hpr : Prime (Polynomial.C (Polynomial.X : Polynomial k)) :=
      Polynomial.prime_C_iff.2 Polynomial.prime_X
    obtain ⟨n, c, hc, h⟩ := WfDvdMonoid.max_power_factor hP hpr.irreducible
    exact ⟨n, c, hc, h⟩
  have h1 : Polynomial.aeval φ P' = 0 := by
    rw [map_mul, map_pow, Polynomial.aeval_C] at h0
    refine (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ ?_)
    rw [algebraMap_poly, Polynomial.map_X, Polynomial.coe_X]; exact X_ne_zero
  refine ⟨P'.map (Polynomial.evalRingHom 0), fun h => hP' ?_, ?_⟩
  · rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have := congrArg (Polynomial.coeff · i) h
    simpa using this
  · have h2 := congrArg (constantCoeff (R := ℂ)) h1
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h2
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← h2]
    congr 1
    exact RingHom.ext fun p => by
      rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_poly,
        ← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_map,
        Polynomial.coeff_zero_eq_eval_zero]
      rfl

/-- For an algebraically closed base field: if a power series is algebraic
over `k(t)`, then its coefficients are in `k`. -/
theorem coeff_mem_range [IsAlgClosed k] (m : ℕ) : ∀ {φ : ℂ⟦X⟧}, IsAlgebraic (Polynomial k) φ →
    ∃ c : k, algebraMap k ℂ c = coeff m φ := by
  have h0 : ∀ {φ : ℂ⟦X⟧}, IsAlgebraic (Polynomial k) φ →
      ∃ c : k, algebraMap k ℂ c = constantCoeff φ := fun {φ} h => by
    let L := IntermediateField.adjoin k {constantCoeff φ}
    have : Algebra.IsAlgebraic k L :=
      IntermediateField.isAlgebraic_adjoin_simple (constantCoeff_alg h).isIntegral
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := L)).2
      ⟨_, IntermediateField.mem_adjoin_simple_self k _⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  induction m with
  | zero => intro φ h; rw [coeff_zero_eq_constantCoeff_apply]; exact h0 h
  | succ m ih =>
    intro φ h
    obtain ⟨c, hc⟩ := h0 h
    have h1 : X * (mk fun p => coeff (p + 1) φ) = φ - C (constantCoeff φ) := by
      rw [sub_eq_of_eq_add (eq_X_mul_shift_add_const φ)]
    have h2 := ih (φ := mk fun p => coeff (p + 1) φ) (alg_of_X_mul (by
      rw [h1, ← hc]; exact h.sub (alg_C k c)))
    rwa [coeff_mk] at h2

theorem coeff_mem_Qbar {φ : ℂ⟦X⟧} (h : IsAlgebraic (Polynomial KZ.Qbar) φ) (m : ℕ) :
    coeff m φ ∈ KZ.Qbar := by
  obtain ⟨c, hc⟩ := coeff_mem_range m h
  rw [← hc]; exact c.2

/-- The derivative of an algebraic power series is algebraic. -/
theorem alg_derivative {φ : ℂ⟦X⟧} (h : IsAlgebraic (Polynomial ℂ) φ) :
    IsAlgebraic (Polynomial ℂ) (d⁄dX φ) := by
  classical
  -- a relation of minimal degree
  obtain ⟨P, ⟨hP, h0⟩, hmin⟩ : ∃ P : Polynomial (Polynomial ℂ),
      (P ≠ 0 ∧ Polynomial.aeval φ P = 0) ∧
      ∀ Q : Polynomial (Polynomial ℂ), Q ≠ 0 → Polynomial.aeval φ Q = 0 →
        P.natDegree ≤ Q.natDegree := by
    have hex : ∃ d, ∃ P : Polynomial (Polynomial ℂ),
        (P ≠ 0 ∧ Polynomial.aeval φ P = 0) ∧ P.natDegree = d := by
      obtain ⟨P, h1, h2⟩ := h; exact ⟨_, P, ⟨h1, h2⟩, rfl⟩
    obtain ⟨P, h1, h2⟩ := Nat.find_spec hex
    exact ⟨P, h1, fun Q h3 h4 => h2 ▸ Nat.find_min' hex ⟨Q, ⟨h3, h4⟩, rfl⟩⟩
  have hd : P.natDegree ≠ 0 := fun h1 => by
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 h1
    rw [Polynomial.aeval_C] at h0
    exact hP (by rw [algebraMap_poly_injective (h0.trans (map_zero _).symm), map_zero])
  have h1 : Polynomial.aeval φ (Polynomial.derivative P) ≠ 0 := fun h1 => by
    have h2 : Polynomial.derivative P ≠ 0 := fun h => hd (Polynomial.derivative_eq_zero.1 h)
    exact absurd (hmin _ h2 h1) (not_le.2 (Polynomial.natDegree_derivative_lt hd))
  -- the derivative of the relation
  have h2 : ∀ Q : Polynomial (Polynomial ℂ), ∃ R : ℂ⟦X⟧, IsAlgebraic (Polynomial ℂ) R ∧
      d⁄dX (Polynomial.aeval φ Q) = R + Polynomial.aeval φ (Polynomial.derivative Q) * d⁄dX φ := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨R, h3, h4⟩ := hp
      obtain ⟨R', h5, h6⟩ := hq
      refine ⟨R + R', h3.add h5, ?_⟩
      rw [map_add, map_add, h4, h6, map_add, map_add]; ring
    | monomial n a =>
      refine ⟨((Polynomial.derivative a : Polynomial ℂ) : ℂ⟦X⟧) * φ ^ n,
        (alg_coe _).mul (h.pow n), ?_⟩
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        algebraMap_poly, algebraMap_poly, Algebra.algebraMap_self, Polynomial.map_id,
        Polynomial.map_id, Derivation.leibniz, derivative_pow, derivative_coe]
      simp only [smul_eq_mul, Polynomial.coe_mul]
      have : ((n : Polynomial ℂ) : ℂ⟦X⟧) = (n : ℂ⟦X⟧) := by
        exact map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) n
      rw [this]; ring
  obtain ⟨R, h3, h4⟩ := h2 P
  rw [h0, map_zero] at h4
  have h5 : IsAlgebraic (Polynomial ℂ) (Polynomial.aeval φ (Polynomial.derivative P)) := by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem (S := Subalgebra.algebraicClosure (Polynomial ℂ) ℂ⟦X⟧)
      fun i _ => (h.pow i).smul _
  refine alg_of_mul h1 h5 ?_
  rw [show Polynomial.aeval φ (Polynomial.derivative P) * d⁄dX φ = -R by linear_combination -h4]
  exact h3.neg

end PS

/-! ## The moment functional on `ℂ[X]` and rational generating functions -/

/-- The linear functional on `ℂ[X]` with `X^m ↦ a m`. -/
def momL (a : ℕ → ℂ) : Polynomial ℂ →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun n => LinearMap.toSpanSingleton ℂ ℂ (a n)

theorem momL_C_mul_X_pow (a : ℕ → ℂ) (c : ℂ) (m : ℕ) :
    momL a (Polynomial.C c * Polynomial.X ^ m) = c * a m := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, momL, Polynomial.lsum_apply]
  exact Polynomial.sum_monomial_index _ _ (map_zero _)

theorem momL_X_pow (a : ℕ → ℂ) (m : ℕ) : momL a (Polynomial.X ^ m) = a m := by
  simpa using momL_C_mul_X_pow a 1 m

/-- A linear functional on `ℂ[X]` is determined by the moments. -/
theorem eq_momL {a : ℕ → ℂ} {L : Polynomial ℂ →ₗ[ℂ] ℂ} (h : ∀ m : ℕ, L (Polynomial.X ^ m) = a m) :
    L = momL a := by
  refine Polynomial.lhom_ext' fun m => LinearMap.ext_ring ?_
  have h1 : (Polynomial.monomial m (1 : ℂ)) = Polynomial.X ^ m := Polynomial.monomial_one_right_eq_X_pow m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h, momL_X_pow]

theorem momL_finsum {a : ℕ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ}
    (ha : ∀ m, a m = ∑ α ∈ S, c α * α ^ m) (p : Polynomial ℂ) :
    momL a p = ∑ α ∈ S, c α * p.eval α := by
  let L : Polynomial ℂ →ₗ[ℂ] ℂ := ∑ α ∈ S, c α • Polynomial.leval α
  have : L = momL a := eq_momL fun m => by simp [L, ha, LinearMap.sum_apply]
  rw [← this]; simp [L, LinearMap.sum_apply]

/-- If the generating function of `a` is rational, then the moment functional vanishes on a non-zero
ideal. -/
theorem exists_annihilator {a : ℕ → ℂ} (h : ∃ p q : Polynomial ℂ, q ≠ 0 ∧
    (q : PowerSeries ℂ) * PowerSeries.mk a = p) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ p, momL a (p * Q) = 0 := by
  obtain ⟨p, q, hq, h⟩ := h
  set N := max q.natDegree (p.natDegree + 1)
  have h2 : ∀ (m : ℕ) (q : Polynomial ℂ), q.natDegree ≤ N →
      momL a (Polynomial.X ^ m * Polynomial.reflect N q) =
        PowerSeries.coeff (m + N) ((q : PowerSeries ℂ) * PowerSeries.mk a) := by
    intro m
    refine Polynomial.induction_with_natDegree_le _ N (by simp) (fun n r _ hn => ?_)
      fun f g _ _ hf hg => ?_
    · rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hn, mul_left_comm, ← pow_add,
        momL_C_mul_X_pow, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul,
        show m + N = m + (N - n) + n by omega, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
    · rw [Polynomial.reflect_add, mul_add, map_add, hf, hg, Polynomial.coe_add, add_mul, map_add]
  have h1 : ∀ m, momL a (Polynomial.X ^ m * Polynomial.reflect N q) = 0 := by
    intro m
    rw [h2 m q (le_max_left _ _), h, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans (Nat.le_add_left _ _)))
  exact ⟨_, by simpa using hq, vanish_mul h1⟩

/-- A finite sum `Σ c_α α^m` has a rational generating function. -/
theorem rational_of_finsum {a : ℕ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ}
    (ha : ∀ m, a m = ∑ α ∈ S, c α * α ^ m) : ∃ p q : Polynomial ℂ, q ≠ 0 ∧
    (q : PowerSeries ℂ) * PowerSeries.mk a = p := by
  classical
  obtain rfl : a = fun m => ∑ α ∈ S, c α * α ^ m := funext ha
  clear ha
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
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by ext m; simp⟩
  | insert α S hα ih =>
    obtain ⟨p, q, hq, h⟩ := ih
    refine ⟨Polynomial.C (c α) * q + (1 - Polynomial.C α * Polynomial.X) * p,
      (1 - Polynomial.C α * Polynomial.X) * q, mul_ne_zero (h2 _) hq, ?_⟩
    have h4 : PowerSeries.mk (fun m => ∑ β ∈ insert α S, c β * β ^ m) =
        PowerSeries.C (c α) * PowerSeries.mk (fun m => α ^ m) +
          PowerSeries.mk (fun m => ∑ β ∈ S, c β * β ^ m) := by
      ext m; simp [Finset.sum_insert hα]
    rw [h4, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, ← h,
      Polynomial.coe_C]
    linear_combination (q : PowerSeries ℂ) * PowerSeries.C (c α) * h1 α

end SemialgMoments

end
