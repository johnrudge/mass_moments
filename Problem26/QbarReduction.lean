module

public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Reduction to algebraic coefficients (paper, Proposition 3.1)

`exists_algebraic_of_moments_vanish` is the statement. Proof: the moment conditions are polynomial
equations over `ℚ` in the coefficients; `f` is a complex point of the variety cut out by them
together with `t · c_{α₀} = 1`, so the ideal is proper and (Nullstellensatz over
`algebraicClosure ℚ ℂ`) has an algebraic point.
-/

open MvPolynomial MeasureTheory Finset

@[expose] public section

namespace Problem26.Qbar

variable {σ : Type*} [Fintype σ]

lemma integral_monomial_cube (s : σ →₀ ℕ) :
    ∫ x in Set.Icc (0 : σ → ℝ) 1, ∏ i, x i ^ s i = ∏ i, (((s i : ℝ) + 1)⁻¹) := by
  have hset : Set.Icc (0 : σ → ℝ) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [← Set.pi_univ_Icc]; rfl
  rw [hset, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun i (t : ℝ) => t ^ s i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

/-! ### Complex moments -/

/-- The formal integral over the unit cube for complex polynomials: `x^s ↦ ∏_i 1/(s_i+1)`. -/
noncomputable def cubeIntC (g : MvPolynomial σ ℂ) : ℂ :=
  ∑ s ∈ g.support, g.coeff s / ∏ i, ((s i : ℂ) + 1)

lemma cubeIntC_eq_sum_of_subset (g : MvPolynomial σ ℂ) {T : Finset (σ →₀ ℕ)}
    (hT : g.support ⊆ T) :
    cubeIntC g = ∑ s ∈ T, g.coeff s / ∏ i, ((s i : ℂ) + 1) := by
  unfold cubeIntC
  refine Finset.sum_subset hT fun s _ hs => ?_
  rw [notMem_support_iff.mp hs, zero_div]

lemma cubeIntC_C (c : ℂ) : cubeIntC (C c : MvPolynomial σ ℂ) = c := by
  rw [cubeIntC_eq_sum_of_subset _ (T := {0}) (by rw [C_apply]; exact support_monomial_subset),
    Finset.sum_singleton]
  simp

/-- The formal complex cube integral is the genuine integral over `[0,1]^σ`. -/
theorem integral_eval_eq_cubeIntC (g : MvPolynomial σ ℂ) :
    ∫ x in Set.Icc (0 : σ → ℝ) 1, eval (fun i => (x i : ℂ)) g = cubeIntC g := by
  have h1 : ∀ x : σ → ℝ, eval (fun i => (x i : ℂ)) g
      = ∑ s ∈ g.support, g.coeff s * ((∏ i, x i ^ s i : ℝ) : ℂ) := by
    intro x
    rw [eval_eq']
    push_cast
    rfl
  simp_rw [h1]
  rw [integral_finsetSum]
  · unfold cubeIntC
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul, integral_complex_ofReal, integral_monomial_cube]
    push_cast
    rw [div_eq_mul_inv, Finset.prod_inv_distrib]
  · intro s _
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    fun_prop

/-! ### Reduction to algebraic coefficients -/

/-- The formal cube integral for polynomials with coefficients in any `ℚ`-algebra. -/
noncomputable def cubeIntA {R : Type*} [CommRing R] [Algebra ℚ R] (g : MvPolynomial σ R) : R :=
  ∑ s ∈ g.support, (∏ i, ((s i : ℚ) + 1))⁻¹ • g.coeff s

lemma cubeIntC_map {R : Type*} [CommRing R] [Algebra ℚ R] (φ : R →ₐ[ℚ] ℂ)
    (G : MvPolynomial σ R) : cubeIntC (map (φ : R →+* ℂ) G) = φ (cubeIntA G) := by
  rw [cubeIntC_eq_sum_of_subset _ (support_map_subset _ _), cubeIntA, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_map, map_smul]
  simp [Algebra.smul_def, div_eq_inv_mul]

/-- The generic polynomial with support `S`: the coefficient of `x^s` is the variable `X (some s)`
(the extra variable `X none` is used for the normalisation `t · c_{α₀} = 1`). -/
noncomputable def genericPoly (S : Finset (σ →₀ ℕ)) :
    MvPolynomial σ (MvPolynomial (Option S) ℚ) :=
  ∑ s : S, monomial (s : σ →₀ ℕ) (X (some s))

omit [Fintype σ] in
lemma map_genericPoly {S : Finset (σ →₀ ℕ)} {A : Type*} [CommRing A]
    (φ : MvPolynomial (Option S) ℚ →+* A) :
    map φ (genericPoly S) = ∑ s : S, monomial (s : σ →₀ ℕ) (φ (X (some s))) := by
  simp [genericPoly, map_sum, map_monomial]

omit [Fintype σ] in
lemma coeff_genericPoly {S : Finset (σ →₀ ℕ)} {s : σ →₀ ℕ} (hs : s ∈ S) :
    (genericPoly S).coeff s = X (some ⟨s, hs⟩) := by
  classical
  rw [genericPoly, coeff_sum, Fintype.sum_eq_single ⟨s, hs⟩]
  · simp [coeff_monomial]
  · intro t ht
    rw [coeff_monomial, ite_eq_right_iff.mpr]
    intro h
    exact absurd (Subtype.ext h) ht

/-- **Reduction to algebraic coefficients** (paper, Proposition 3.1). If a nonzero complex
polynomial has all moments `∫_{[0,1]^σ} f^m` (`m ≥ 1`) equal to zero, then so does some non-constant
polynomial whose coefficients are algebraic numbers. -/
theorem exists_algebraic_of_moments_vanish (f : MvPolynomial σ ℂ) (hf : f ≠ 0)
    (hmom : ∀ m ≥ 1, cubeIntC (f ^ m) = 0) :
    ∃ g : MvPolynomial σ ℂ, (∀ s, IsAlgebraic ℚ (g.coeff s)) ∧ (∀ c : ℂ, g ≠ C c) ∧
      ∀ m ≥ 1, cubeIntC (g ^ m) = 0 := by
  classical
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hf
  obtain ⟨s0, hs0⟩ := hne
  set S := f.support with hS
  let F := genericPoly S
  let P : ℕ → MvPolynomial (Option S) ℚ := fun m => cubeIntA (F ^ m)
  let e : MvPolynomial (Option S) ℚ := X none * X (some ⟨s0, hs0⟩) - 1
  let I : Ideal (MvPolynomial (Option S) ℚ) :=
    Ideal.span ({e} ∪ Set.range (fun m : ℕ => P (m + 1)))
  have hPI : ∀ m ≥ 1, P m ∈ I := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact Ideal.subset_span (Or.inr ⟨k, rfl⟩)
  have heI : e ∈ I := Ideal.subset_span (Or.inl rfl)
  -- the complex point coming from `f`
  let x : Option S → ℂ := fun j => Option.elim j (f.coeff s0)⁻¹ (fun s => f.coeff s)
  have hFx : map ((aeval x : MvPolynomial (Option S) ℚ →ₐ[ℚ] ℂ) : _ →+* ℂ) F = f := by
    rw [map_genericPoly]
    conv_rhs => rw [f.as_sum]
    rw [← Finset.sum_coe_sort S]
    refine Fintype.sum_congr _ _ fun s => ?_
    simp [x]
  have hI : I ≠ ⊤ := by
    intro htop
    have hle : I ≤ RingHom.ker (aeval x : MvPolynomial (Option S) ℚ →ₐ[ℚ] ℂ) := by
      rw [Ideal.span_le]
      rintro p (hp | ⟨m, rfl⟩)
      · rw [Set.mem_singleton_iff] at hp
        subst hp
        have hc : f.coeff s0 ≠ 0 := mem_support_iff.mp hs0
        simp [e, x, inv_mul_cancel₀ hc]
      · show aeval x (cubeIntA (F ^ (m + 1))) = 0
        rw [← cubeIntC_map, map_pow, hFx]
        exact hmom (m + 1) (by omega)
    have h1 : (1 : MvPolynomial (Option S) ℚ) ∈ I := htop ▸ Submodule.mem_top
    have := hle h1
    simp at this
  obtain ⟨J, hJmax, hIJ⟩ := Ideal.exists_le_maximal I hI
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJmax
  have hyI : ∀ p ∈ I, aeval y p = 0 := by
    intro p hp
    have : p ∈ vanishingIdeal ℚ ({y} : Set (Option S → K)) := hy ▸ hIJ hp
    exact (mem_vanishingIdeal_singleton_iff y p).mp this
  let ψ : MvPolynomial (Option S) ℚ →ₐ[ℚ] ℂ := K.val.comp (aeval y)
  have hψI : ∀ p ∈ I, ψ p = 0 := by
    intro p hp
    simp [ψ, hyI p hp]
  let g := map (ψ : MvPolynomial (Option S) ℚ →+* ℂ) F
  have hmomg : ∀ m ≥ 1, cubeIntC (g ^ m) = 0 := by
    intro m hm
    rw [← map_pow, cubeIntC_map]
    exact hψI _ (hPI m hm)
  refine ⟨g, ?_, ?_, hmomg⟩
  · intro s
    rw [coeff_map]
    exact mem_algebraicClosure_iff.mp (aeval y (F.coeff s)).2
  · intro c hc
    have h1 := hmomg 1 le_rfl
    rw [pow_one, hc, cubeIntC_C] at h1
    subst h1
    have hg0 : g.coeff s0 = 0 := by rw [hc]; simp
    rw [coeff_map, coeff_genericPoly hs0] at hg0
    have he := hψI e heI
    simp only [e, map_sub, map_mul, map_one] at he
    change ψ (X (some ⟨s0, hs0⟩)) = 0 at hg0
    rw [hg0, mul_zero] at he
    exact zero_ne_one (sub_eq_zero.mp he)

end Problem26.Qbar

end
