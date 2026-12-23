module

public import SemialgMoments.Disc

/-!
# Theorem 10.4 of paper, without compact support

`theorem_disc` of `Disc.lean` assumes that `μ₁ = g ν` has compact support. Here only the absolute
convergence of its moments is assumed, as in the manuscript. The proof is the same.
-/

open MeasureTheory MvPolynomial Problem26

@[expose] public section

namespace SemialgMoments

/-- **Theorem 10.4** (`thm:disc`). `μ₀ = h dx` on `A`, `μ₁ = g ν` (every complex measure has this
form, with `ν` its total variation and `|g| = 1`). -/
theorem theorem_disc_general {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAlgPolytopeUnion A)
    (h : MvPolynomial (Fin n) ℂ) (hh : ∀ s, h.coeff s ∈ KZ.Qbar) (h0 : ∫ x in A, evR h x ≠ 0)
    (ν : Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℂ)
    (hi₁ : ∀ β : Fin n →₀ ℕ, Integrable (fun x => (∏ i, (x i : ℂ) ^ β i) * g x) ν)
    (hmom : ∀ β : Fin n →₀ ℕ, ∃ q : Polynomial KZ.Qbar,
      ∫ x, (∏ i, (x i : ℂ) ^ β i) * g x ∂ν = (Real.pi : ℂ) * Polynomial.aeval (Real.pi : ℂ) q)
    (f : MvPolynomial (Fin n) ℂ)
    (hv : ∃ m₀, ∀ m ≥ m₀,
      (∫ x in A, evR f x ^ m * evR h x) + ∫ x, evR f x ^ m * g x ∂ν = 0) : f = 0 := by
  classical
  by_contra hf
  have hP := hA.isPolytopeUnion
  obtain ⟨-, k, V, hV, -, hAV⟩ := hA
  obtain ⟨m₀, hv⟩ := hv
  choose q hq using hmom
  -- the moments of `μ₀`
  have hmon : ∀ (s : Fin n →₀ ℕ) x, (∏ i, (x i : ℂ) ^ s i) * evR h x =
      evR (monomial s 1 * h) x := fun s x => by
    simp only [evR, map_mul, eval_monomial, one_mul]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hu : ∀ s : Fin n →₀ ℕ, ∫ x in A, (∏ i, (x i : ℂ) ^ s i) * evR h x ∈ KZ.Qbar := fun s => by
    simp only [hmon]
    refine polytope_integral_mem_Qbar V hV hAV _ fun t => ?_
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul]; exact hh _
    · exact zero_mem _
  have hi₀ : ∀ s : Fin n →₀ ℕ, IntegrableOn (fun x => (∏ i, (x i : ℂ) ^ s i) * evR h x) A := fun s =>
    ((continuous_monomial s).mul (continuous_evR h)).continuousOn.integrableOn_compact hP.isCompact
  have hfunc : ∀ p : MvPolynomial (Fin n) ℂ, ∀ m : ℕ, ∫ x in A, evR p x ^ m * evR h x =
      func (fun s => ∫ x in A, (∏ i, (x i : ℂ) ^ s i) * evR h x) (p ^ m) := fun p m => by
    rw [← integral_func _ _ hi₀]
    simp only [evR, map_pow]
  obtain ⟨f', hf', hv'⟩ := exists_reduction (fun s => ⟨_, hu s⟩) q hf m₀ fun m hm => by
    rw [← hv m hm, hfunc]
    have h1 := integral_func ν g hi₁ (f ^ m)
    simp only [evR, map_pow] at h1
    simp only [evR]
    rw [h1, func, func, func, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hq, mul_add]
  have hinj : Function.Injective (algebraMap KZ.Qbar ℂ) := (algebraMap KZ.Qbar ℂ).injective
  have h1 := corollary_polytope theorem_poly_i hP (map (algebraMap KZ.Qbar ℂ) f') h
    (fun h => hf' (map_injective _ hinj (h.trans (map_zero _).symm))) ⟨m₀, fun m hm => by
      rw [hfunc, ← map_pow]
      have h2 := func_map (algebraMap KZ.Qbar ℂ) (fun s => (⟨_, hu s⟩ : KZ.Qbar)) (f' ^ m)
      rw [hv' m hm, map_zero] at h2
      exact h2⟩ 0
  simp only [pow_zero, one_mul] at h1
  exact h0 h1

end SemialgMoments

end
