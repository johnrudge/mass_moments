module

public import SemialgMoments.PairThms
public import SemialgMoments.PolyDefs
public import SemialgMoments.Specialise
public import Problem26.S1.Poly
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.SAMeasure

/-!
# Polynomials with arbitrary complex coefficients (paper, Theorem 1.9 (i), (ii), Corollary 1.10)

`theorem_poly_i`, `theorem_poly_iii`, `corollary_cube` (the unit cube case).
-/

open MeasureTheory Set Filter Problem26 OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Polynomials on the cube as a semialgebraic pair -/

theorem continuous_evR {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Continuous (evR f) :=
  (MvPolynomial.continuous_eval f).comp (by fun_prop)

theorem sa_evR {n : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : ∀ s, f.coeff s ∈ KZ.Qbar) :
    Geo.SA ∅ (evR f) := by
  have h1 := Problem26.S1.sa_eval_poly fun s => mem_algebraicClosure_iff.1 (hf s)
  have h2 : Geo.SA ∅ (fun (x : Fin n → ℝ) (i : Fin n) => (x i : ℂ)) :=
    Geo.SA.pi fun i => by sadef
  exact h1.comp h2

/-- The zero set of a non-zero complex polynomial is a null set of `ℝⁿ`. -/
theorem ae_evR_ne_zero {n : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f ≠ 0) :
    ∀ᵐ x : Fin n → ℝ, evR f x ≠ 0 := by
  classical
  -- a real-linear functional `φ` with `φ ∘ f` a non-zero real polynomial
  have key : ∀ φ : ℂ →ₗ[ℝ] ℝ, (∃ s, φ (f.coeff s) ≠ 0) → ∀ᵐ x : Fin n → ℝ, evR f x ≠ 0 := by
    rintro φ ⟨s, hs⟩
    let p : MvPolynomial (Fin n) ℝ := ∑ t ∈ f.support, MvPolynomial.monomial t (φ (f.coeff t))
    have hp : p ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.coeff s) h0
      have hs' : s ∈ f.support := MvPolynomial.mem_support_iff.2 fun h =>
        hs ((congrArg φ h).trans (map_zero φ))
      simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        Finset.sum_ite_eq', hs', ite_true] at h1
      exact hs h1
    filter_upwards [Geo.SA.ae_eval_ne_zero hp] with x hx h0
    apply hx
    have h1 : MvPolynomial.eval x p = φ (evR f x) := by
      rw [evR, MvPolynomial.eval_eq' _ f, map_sum, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h2 : f.coeff t * ∏ i, (x i : ℂ) ^ t i = (∏ i, x i ^ t i : ℝ) • f.coeff t := by
        rw [Complex.real_smul]; push_cast; ring
      rw [h2, map_smul, MvPolynomial.eval_monomial, smul_eq_mul, mul_comm, Finsupp.prod_fintype]
      intro i; exact pow_zero _
    rw [h1, h0, map_zero]
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hf
  by_cases h : (f.coeff s).re = 0
  · exact key Complex.imLm ⟨s, fun h' => hs (Complex.ext h h')⟩
  · exact key Complex.reLm ⟨s, h⟩

theorem mul_indicator_cube {n : ℕ} (f h : MvPolynomial (Fin n) ℂ) (m : ℕ) :
    (fun x => evR f x ^ m * (Icc 0 1).indicator (evR h) x) =
      (Icc 0 1).indicator fun x => evR f x ^ m * evR h x := by
  ext x; by_cases hx : x ∈ Icc (0 : Fin n → ℝ) 1 <;> simp [hx]

section Pair

variable {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
  (hf : ∀ i s, (f i).coeff s ∈ KZ.Qbar) (hh : ∀ i s, (h i).coeff s ∈ KZ.Qbar)

/-- The semialgebraic pair `(f_i, h_i 1_{[0,1]^{n_i}})`, for algebraic coefficients. -/
def polyPair : SemialgPair where
  r := r
  N := n
  f i := evR (f i)
  g i := (Icc 0 1).indicator (evR (h i))
  semialg_f i := semialgFun_iff.2 (sa_evR (hf i))
  semialg_g i := semialgFun_iff.2 (by
    classical
    have h1 := sa_evR (hh i)
    have h2 : (Icc (0 : Fin (n i) → ℝ) 1).indicator (evR (h i)) =
        fun x => if ∀ j, 0 ≤ x j ∧ x j ≤ 1 then evR (h i) x else 0 := by
      ext x
      simp only [indicator, mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply, Pi.one_apply]
    rw [h2]; sadef)
  integrable i m := by
    rw [mul_indicator_cube, integrable_indicator_iff measurableSet_Icc]
    exact (((continuous_evR _).pow m).mul (continuous_evR _)).continuousOn.integrableOn_compact
      isCompact_Icc

theorem polyPair_moment (m : ℕ) : (polyPair f h hf hh).moment m = polyMoment f h m := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_indicator measurableSet_Icc]
  exact congrArg (fun F => ∫ x, F x) (mul_indicator_cube (f i) (h i) m)

theorem polyPair_mass (h0 : ∀ i, f i ≠ 0) :
    (polyPair f h hf hh).mass {0}ᶜ = polyMoment f h 0 := by
  rw [← polyPair_moment f h hf hh]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (polyPair f h hf hh).f i ⁻¹' {0}ᶜ =ᵐ[volume] univ :=
    eventuallyEqSet_univ.2 (ae_evR_ne_zero (h0 i))
  rw [setIntegral_congr_set h1, setIntegral_univ]
  simp only [pow_zero, one_mul]

end Pair

/-! ## Theorem 1.9 (i) -/

/-- **Theorem 1.9 (i)**: if `M_m = 0` for all large `m`, then `M_m = 0` for all `m ≥ 0`. -/
theorem theorem_poly_i {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i, f i ≠ 0) (h0 : ∃ m₀, ∀ m ≥ m₀, polyMoment f h m = 0) :
    ∀ m, polyMoment f h m = 0 := by
  intro j
  by_contra hj
  obtain ⟨m₀, h0⟩ := h0
  obtain ⟨σ, _, G, H, x, hG, hH⟩ := exists_generic f h
  choose s hs using fun i => MvPolynomial.ne_zero_iff.1 (hf i)
  obtain ⟨y, hy, h1, h2⟩ := exists_qbar_point (fun m => momentPoly G H (m₀ + m))
    (fun k : Option (Fin r) => k.elim (momentPoly G H j) fun i => (G i).coeff (s i))
    ⟨x, fun m => by
      rw [aeval_momentPoly]; simp only [hG, hH]; exact h0 _ (Nat.le_add_right _ _), fun k => by
      cases k with
      | none =>
        change MvPolynomial.aeval x (momentPoly G H j) ≠ 0
        rw [aeval_momentPoly]; simpa only [hG, hH] using hj
      | some i =>
        change MvPolynomial.aeval x ((G i).coeff (s i)) ≠ 0
        rw [← coeff_specialise, hG]; exact hs i⟩
  set f' := fun i => specialise y (G i)
  set h' := fun i => specialise y (H i)
  have hf' : ∀ i s, (f' i).coeff s ∈ KZ.Qbar := fun i s => by
    simp only [f', coeff_specialise]; exact aeval_mem_Qbar hy _
  have hh' : ∀ i s, (h' i).coeff s ∈ KZ.Qbar := fun i s => by
    simp only [h', coeff_specialise]; exact aeval_mem_Qbar hy _
  have hne : ∀ i, f' i ≠ 0 := fun i h => by
    refine h2 (some i) ?_
    change MvPolynomial.aeval y ((G i).coeff (s i)) = 0
    rw [← coeff_specialise]
    change (f' i).coeff (s i) = 0
    rw [h]; rfl
  have hj' : polyMoment f' h' j ≠ 0 := by rw [← aeval_momentPoly]; exact h2 none
  have halg : polyMoment f' h' j ∈ KZ.Qbar := by
    rw [← aeval_momentPoly]; exact aeval_mem_Qbar hy _
  obtain ⟨h3, -, h4⟩ := theorem_mass (polyPair f' h' hf' hh') ⟨m₀, fun m hm => by
    rw [polyPair_moment, ← aeval_momentPoly, ← Nat.add_sub_cancel' hm]; exact h1 _⟩
  refine hj' (eq_zero_of_piP halg ?_)
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rwa [polyPair_mass _ _ _ _ hne] at h3
  · rw [← polyPair_moment _ _ hf' hh']; exact h4 j hpos

/-! ## Theorem 1.9 (ii), linear recurrences -/

theorem integrableOn_evR {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    IntegrableOn (evR p) (Icc 0 1) :=
  (continuous_evR p).continuousOn.integrableOn_compact isCompact_Icc

/-- The functional `p ↦ Σ_i ∫ p(f_i) h_i` on `ℂ[T]`. -/
def polyL {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ) :
    Polynomial ℂ →ₗ[ℂ] ℂ where
  toFun p := ∑ i, ∫ x in Icc (0 : Fin (n i) → ℝ) 1, evR (Polynomial.aeval (f i) p * h i) x
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_add (integrableOn_evR _) (integrableOn_evR _)]
    simp only [evR, map_add, add_mul]
  map_smul' c p := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    simp only [evR, map_smul, smul_mul_assoc, MvPolynomial.smul_eval]

section polyL

variable {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)

/-- Moments of `q(f_i)` with densities `Q(f_i) h_i`. -/
theorem polyMoment_aeval (q Q : Polynomial ℂ) (m : ℕ) :
    polyMoment (fun i => Polynomial.aeval (f i) q) (fun i => Polynomial.aeval (f i) Q * h i) m =
      polyL f h (q ^ m * Q) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [evR, map_mul, map_pow, mul_assoc]

theorem polyMoment_eq_polyL (m : ℕ) : polyMoment f h m = polyL f h (Polynomial.X ^ m) := by
  have := polyMoment_aeval f h Polynomial.X 1 m
  simpa only [Polynomial.aeval_X, map_one, one_mul, mul_one] using this

/-- A functional on `ℂ[T]` which vanishes on the multiples `T^m Q` vanishes on the ideal `(Q)`. -/
theorem vanish_mul {L : Polynomial ℂ →ₗ[ℂ] ℂ} {Q : Polynomial ℂ}
    (hL : ∀ m : ℕ, L (Polynomial.X ^ m * Q) = 0) (p : Polynomial ℂ) : L (p * Q) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  | monomial m c =>
    rw [← Polynomial.smul_X_eq_monomial, smul_mul_assoc, map_smul, hL, smul_zero]

/-- The induction on `deg Q`. -/
theorem polyL_eq_zero (hf : ∀ i c, f i ≠ MvPolynomial.C c) :
    ∀ (d : ℕ) (Q : Polynomial ℂ), Q ≠ 0 → Q.natDegree = d → (∀ p, polyL f h (p * Q) = 0) →
      ∀ p, polyL f h p = 0 := by
  intro d
  induction d with
  | zero =>
    intro Q hQ hd hL p
    rw [Polynomial.natDegree_eq_zero] at hd
    obtain ⟨c, rfl⟩ := hd
    have hc : c ≠ 0 := fun h => hQ (by rw [h, map_zero])
    have h1 := hL (p * Polynomial.C c⁻¹)
    rwa [mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, mul_one] at h1
  | succ d ih =>
    intro Q hQ hd hL
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root Q (by
      rw [Polynomial.degree_eq_natDegree hQ, hd]; exact_mod_cast Nat.succ_ne_zero d)
    obtain ⟨Q₁, rfl⟩ := Polynomial.dvd_iff_isRoot.2 ha
    have hQ₁ : Q₁ ≠ 0 := right_ne_zero_of_mul hQ
    have hd₁ : Q₁.natDegree = d := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ₁,
        Polynomial.natDegree_X_sub_C] at hd
      omega
    refine ih Q₁ hQ₁ hd₁ fun p => ?_
    -- (i) for `f_i - a` and `Q₁(f_i) h_i`
    have h1 := theorem_poly_i (fun i => Polynomial.aeval (f i) (Polynomial.X - Polynomial.C a))
      (fun i => Polynomial.aeval (f i) Q₁ * h i) (fun i h0 => hf i a (by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0; exact h0))
      ⟨1, fun m hm => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
        rw [polyMoment_aeval, pow_succ, mul_assoc]; exact hL _⟩ 0
    rw [polyMoment_aeval, pow_zero, one_mul] at h1
    rw [← Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C a),
      Polynomial.modByMonic_X_sub_C_eq_C_eval, add_mul, map_add, ← Polynomial.smul_eq_C_mul,
      map_smul, h1, smul_zero, zero_add, mul_right_comm, mul_comm, ← mul_assoc]
    rw [mul_assoc]; exact hL _

/-- **Theorem 1.9 (ii), linear recurrences**, with the characteristic polynomial `Q` of the recurrence. -/
theorem theorem_poly_iii' (hf : ∀ i c, f i ≠ MvPolynomial.C c) {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (h0 : ∃ m₀, ∀ m ≥ m₀, ∑ j ∈ Q.support, Q.coeff j * polyMoment f h (m + j) = 0) :
    ∀ m, polyMoment f h m = 0 := by
  have hf0 : ∀ i, f i ≠ 0 := fun i h => hf i 0 (by rw [h, map_zero])
  have key : ∀ m, ∑ j ∈ Q.support, Q.coeff j * polyMoment f h (m + j) =
      polyMoment f (fun i => Polynomial.aeval (f i) Q * h i) m := by
    intro m
    have h1 := polyMoment_aeval f h Polynomial.X Q m
    simp only [Polynomial.aeval_X] at h1
    rw [h1]
    conv_rhs => rw [Q.as_sum_support_C_mul_X_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.smul_eq_C_mul, mul_smul_comm, map_smul, ← pow_add, polyMoment_eq_polyL,
      smul_eq_mul]
  simp_rw [key] at h0
  have h1 := theorem_poly_i _ _ hf0 h0
  intro m
  rw [polyMoment_eq_polyL]
  refine polyL_eq_zero f h hf _ Q hQ rfl (vanish_mul fun m => ?_) _
  have h2 := polyMoment_aeval f h Polynomial.X Q m
  simp only [Polynomial.aeval_X] at h2
  rw [← h2]; exact h1 m

/-- **Theorem 1.9 (ii), linear recurrences**: if no `f_i` is constant and `(M_m)` satisfies a non-trivial linear
recurrence with constant coefficients for all large `m`, then `M_m = 0` for all `m ≥ 0`. -/
theorem theorem_poly_iii (hf : ∀ i c, f i ≠ MvPolynomial.C c) {d : ℕ} (a : Fin (d + 1) → ℂ)
    (ha : a ≠ 0) (h0 : ∃ m₀, ∀ m ≥ m₀, ∑ j, a j * polyMoment f h (m + j) = 0) :
    ∀ m, polyMoment f h m = 0 := by
  let Q : Polynomial ℂ := ∑ j : Fin (d + 1), Polynomial.monomial (j : ℕ) (a j)
  have hc : ∀ j : Fin (d + 1), Q.coeff j = a j := by
    intro j
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj]
    simp
  have hs : Q.support ⊆ Finset.range (d + 1) := by
    intro j hj
    rw [Polynomial.mem_support_iff] at hj
    by_contra hj'
    refine hj ?_
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ?_
    exact hj' (Finset.mem_range.2 (h ▸ i.2))
  have hQ : Q ≠ 0 := fun h => ha (funext fun j => by rw [← hc j, h]; simp)
  refine theorem_poly_iii' f h hf hQ ?_
  obtain ⟨m₀, h0⟩ := h0
  refine ⟨m₀, fun m hm => ?_⟩
  rw [← h0 m hm, Finset.sum_subset hs fun j _ hj => by
    rw [Polynomial.notMem_support_iff.1 hj, zero_mul],
    Finset.sum_range fun j => Q.coeff j * polyMoment f h (m + j)]
  exact Finset.sum_congr rfl fun j _ => by rw [hc]

end polyL

/-! ## The cube -/

/-- **Corollary 1.10 for the unit cube**: if `∫ f^m h = 0` for all large `m`, then this holds for
all `m ≥ 0`; in particular `∫ h = 0`. -/
theorem corollary_cube {n : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f ≠ 0)
    (h : MvPolynomial (Fin n) ℂ)
    (h0 : ∃ m₀, ∀ m ≥ m₀, ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m * evR h x = 0) :
    (∀ m : ℕ, ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m * evR h x = 0) ∧
      ∫ x in Icc (0 : Fin n → ℝ) 1, evR h x = 0 := by
  have key : ∀ m, polyMoment (r := 1) (n := fun _ => n) (fun _ => f) (fun _ => h) m =
      ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m * evR h x := fun m => by
    simp only [polyMoment, Finset.univ_unique, Finset.sum_singleton]
  simp_rw [← key] at h0 ⊢
  have h1 := theorem_poly_i _ _ (fun _ => hf) h0
  refine ⟨h1, ?_⟩
  have h2 := h1 0
  rw [key] at h2
  simpa only [pow_zero, one_mul] using h2

end SemialgMoments

end
