module

public import SemialgMoments.New.WeightsElim
public import SemialgMoments.New.WeightsDirichlet

/-!
# Gamma weights with generic exponents (paper, `thm:gamma`)
-/

open MvPolynomial

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {n : ℕ}

theorem gammaL_eq_func (a : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    gammaL a p = func (fun β => ∏ i, rising (a i) (β i)) p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, func]
  exact Finset.sum_congr rfl fun β _ => gammaL_monomial a β _

/-- The values `L_a(x^β)` with `a` as unknowns. -/
def gammaU (n : ℕ) (_m : ℕ) (β : Fin n →₀ ℕ) : MvPolynomial (Fin n) ℚ := ∏ i, rising (X i) (β i)

theorem func_gammaU (m : ℕ) (a : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    func (fun β => aeval a (gammaU n m β)) p = gammaL a p := by
  have h : ∀ (q : MvPolynomial (Fin n) ℚ) k, aeval a (rising q k) = rising (aeval a q) k :=
    fun q k => rising_map (aeval a : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℂ).toRingHom q k
  simp only [gammaL_eq_func, gammaU, map_prod, h, aeval_X]

theorem support_subset_monFin {d : ℕ} {f : MvPolynomial (Fin n) ℂ} :
    f.support ⊆ monFin (Fin n) d ↔ f.IsHomogeneous d := by
  constructor
  · intro h β hβ
    have h1 := mon_sum ⟨β, h (mem_support_iff.2 hβ)⟩
    rw [← finsupp_degree_eq] at h1
    rw [← h1, Finsupp.degree_eq_weight_one]; rfl
  · intro h β hβ
    refine mem_mon ?_
    rw [← finsupp_degree_eq]
    by_contra h'
    exact mem_support_iff.1 hβ (h.coeff_eq_zero h')

/-- `W_d` is Zariski closed and defined over `ℚ`. -/
theorem gammaY_closed (n d : ℕ) : ∃ T : Finset (MvPolynomial (Fin n) ℚ),
    gammaY n d = {a | ∀ Q ∈ T, aeval a Q = 0} := by
  obtain ⟨T, hT⟩ := exceptional_closed (monFin (Fin n) d) (gammaU n)
  refine ⟨T, ?_⟩
  rw [← hT]
  ext a
  simp only [gammaY, Set.mem_ofPred_eq, func_gammaU, support_subset_monFin]

/-- `W_d` contains no point as in `cor:dirichlet`. -/
theorem dirichlet_notMem_gammaY {a : Fin n → ℚ} (ha : ∀ i, 0 < a i)
    (hint : ∀ i j, (¬ ∃ k : ℕ, a i = k) → (¬ ∃ k : ℕ, a j = k) → i = j) (d : ℕ) :
    (fun i => (a i : ℂ)) ∉ gammaY n d := by
  rintro ⟨f, hf0, hf, h⟩
  obtain ⟨m, hm, hm'⟩ := (corollary_dirichlet ha hint hf hf0).exists_gt 0
  exact hm (h m hm')

theorem gammaY_ne_univ (n d : ℕ) : gammaY n d ≠ Set.univ := fun h =>
  dirichlet_notMem_gammaY (n := n) (a := fun _ => 1) (fun _ => one_pos)
    (fun _ _ h => absurd ⟨1, by simp⟩ h) d (h ▸ Set.mem_univ _)

/-- Outside `⋃ W_d`, `L_a(f^m) ≠ 0` for infinitely many `m`. -/
theorem gamma_infinite {a : Fin n → ℂ} (ha : ∀ d ≥ 1, a ∉ gammaY n d) {f : MvPolynomial (Fin n) ℂ}
    {d : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) : {m : ℕ | gammaL a (f ^ m) ≠ 0}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have h0 : ∀ m, N < m → gammaL a (f ^ m) = 0 := fun m hm => by
    by_contra h; exact absurd (hN h) (not_le.2 hm)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨c, rfl⟩ : ∃ c, f = C c :=
      ⟨_, (totalDegree_eq_zero_iff_eq_C).1 (Nat.le_zero.1 hf.totalDegree_le)⟩
    have h1 := h0 (N + 1) (Nat.lt_succ_self _)
    rw [← C_pow, ← monomial_zero', gammaL_monomial] at h1
    simp only [Finsupp.coe_zero, Pi.zero_apply, rising_zero, Finset.prod_const_one, mul_one] at h1
    exact hf0 (by rw [eq_zero_of_pow_eq_zero h1, C_0])
  · refine ha (d * (N + 1)) (Nat.mul_pos hd (Nat.succ_pos _))
      ⟨f ^ (N + 1), pow_ne_zero _ hf0, hf.pow _, fun m hm => ?_⟩
    rw [← pow_mul]
    exact h0 _ (by nlinarith)

/-- `(λ,…,λ)` with `λ ∈ ℂ` transcendental lies in no `W_d`. -/
theorem const_notMem_gammaY {l : ℂ} (hl : Transcendental ℚ l) (d : ℕ) :
    (fun _ : Fin n => l) ∉ gammaY n d := by
  intro hd
  obtain ⟨T, hT⟩ := gammaY_closed n d
  have h1 := dirichlet_notMem_gammaY (n := n) (a := fun _ => 1) (fun _ => one_pos)
    (fun _ _ h => absurd ⟨1, by simp⟩ h) d
  rw [hT] at h1 hd
  simp only [Set.mem_ofPred_eq, not_forall] at h1
  obtain ⟨Q, hQT, hQ⟩ := h1
  let q : Polynomial ℚ := aeval (fun _ => Polynomial.X) Q
  have h4 : ∀ s : ℂ, Polynomial.aeval s q = aeval (fun _ => s) Q := by
    intro s
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Polynomial.aeval_X]
  refine hl ⟨q, fun h => hQ ?_, (h4 l).trans (hd Q hQT)⟩
  have := h4 1
  rw [h, map_zero] at this
  simpa using this.symm

end SemialgMoments

end
