module

public import SemialgMoments.PolytopeQbar
public import SemialgMoments.PolyThms
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Measures with moments in `π ℚ̄[π]` (paper, `thm:disc`)

`theorem_disc`: let `μ₀` have a density `h` with algebraic coefficients on a finite union `A` of
polytopes with algebraic vertices, `∫_A h ≠ 0`, and let `μ₁ = g ν` be a compactly supported complex
measure with all moments in `π ℚ̄[π]`. If `∫ f^m d(μ₀ + μ₁) = 0` for all large `m`, then `f = 0`.
-/

open MeasureTheory MvPolynomial Problem26

@[expose] public section

namespace SemialgMoments

/-! ### Linear functionals on polynomials -/

/-- The linear functional on polynomials with the values `u s` on the monomials. -/
noncomputable def func {τ B : Type*} [CommRing B] (u : (τ →₀ ℕ) → B) (p : MvPolynomial τ B) : B :=
  ∑ s ∈ p.support, AddMonoidAlgebra.coeff p s * u s

theorem func_eq {τ B : Type*} [CommRing B] (u : (τ →₀ ℕ) → B) {p : MvPolynomial τ B}
    {S : Finset (τ →₀ ℕ)} (h : p.support ⊆ S) :
    func u p = ∑ s ∈ S, AddMonoidAlgebra.coeff p s * u s :=
  Finset.sum_subset h fun s _ hs => by rw [notMem_support_iff.1 hs, zero_mul]

theorem func_map {τ B B' : Type*} [CommRing B] [CommRing B'] (φ : B →+* B') (u : (τ →₀ ℕ) → B)
    (p : MvPolynomial τ B) : func (fun s => φ (u s)) (map φ p) = φ (func u p) := by
  rw [func_eq _ (support_map_subset φ p), func, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [coeff_map, map_mul]

theorem func_C_mul {τ B : Type*} [CommRing B] (u : (τ →₀ ℕ) → B) (c : B) (p : MvPolynomial τ B) :
    func u (C c * p) = c * func u p := by
  have h : (C c * p).support ⊆ p.support := by rw [C_mul']; exact support_smul
  rw [func_eq u h, func, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [coeff_C_mul, mul_assoc]

theorem integral_func {n : ℕ} (μ : Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℂ)
    (hg : ∀ s : Fin n →₀ ℕ, Integrable (fun x => (∏ i, (x i : ℂ) ^ s i) * g x) μ)
    (p : MvPolynomial (Fin n) ℂ) :
    ∫ x, evR p x * g x ∂μ = func (fun s => ∫ x, (∏ i, (x i : ℂ) ^ s i) * g x ∂μ) p := by
  have h1 : ∀ x, evR p x * g x =
      ∑ s ∈ p.support, AddMonoidAlgebra.coeff p s * ((∏ i, (x i : ℂ) ^ s i) * g x) := fun x => by
    rw [evR, eval_eq', Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun s _ => (hg s).const_mul _, func]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

/-! ### Descent of solutions to an algebraically closed field -/

/-- Polynomial equations and an inequation over an algebraically closed field `K` with a solution in
an extension have a solution in `K`. -/
theorem exists_point_descent {K k σ ι : Type*} [Field K] [IsAlgClosed K] [Field k] [Finite σ]
    (ψ : K →+* k) (eqs : ι → MvPolynomial σ K) (N : MvPolynomial σ K) (c : σ → k)
    (h1 : ∀ i, eval₂Hom ψ c (eqs i) = 0) (h2 : eval₂Hom ψ c N ≠ 0) :
    ∃ y : σ → K, (∀ i, eval y (eqs i) = 0) ∧ eval y N ≠ 0 := by
  classical
  let j : MvPolynomial σ K →ₐ[K] MvPolynomial (Option σ) K := rename some
  let e : MvPolynomial (Option σ) K := X none * j N - 1
  let I : Ideal (MvPolynomial (Option σ) K) := Ideal.span ({e} ∪ Set.range fun i => j (eqs i))
  let c' : Option σ → k := fun o => o.elim (eval₂Hom ψ c N)⁻¹ c
  have hj : ∀ p, eval₂Hom ψ c' (j p) = eval₂Hom ψ c p := fun p => by
    simp only [j, coe_eval₂Hom, eval₂_rename]; rfl
  have hI : I ≠ ⊤ := by
    intro htop
    have hle : I ≤ RingHom.ker (eval₂Hom ψ c') := by
      rw [Ideal.span_le]
      rintro p (hp | ⟨i, rfl⟩)
      · rw [Set.mem_singleton_iff] at hp
        subst hp
        have h1 : eval₂Hom ψ c' (X none) = (eval₂Hom ψ c N)⁻¹ := eval₂Hom_X' _ _ _
        change eval₂Hom ψ c' e = 0
        rw [map_sub, map_mul, hj, h1, inv_mul_cancel₀ h2, map_one, sub_self]
      · change eval₂Hom ψ c' (j (eqs i)) = 0
        rw [hj, h1]
    have h1 : (1 : MvPolynomial (Option σ) K) ∈ I := htop ▸ Submodule.mem_top
    have := hle h1
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  have hyI : ∀ p ∈ I, aeval y p = 0 := fun p hp =>
    (mem_vanishingIdeal_singleton_iff y p).mp (hy ▸ hIJ hp)
  have hj' : ∀ p, aeval y (j p) = eval (fun s => y (some s)) p := fun p => by
    simp only [j, aeval_rename]; rw [aeval_eq_eval]; rfl
  refine ⟨fun s => y (some s), fun i => ?_, fun h0 => ?_⟩
  · rw [← hj']; exact hyI _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
  · have h3 := hyI e (Ideal.subset_span (Or.inl rfl))
    rw [map_sub, map_mul, hj', h0, mul_zero, map_one, zero_sub] at h3
    exact one_ne_zero (neg_eq_zero.1 h3)

/-! ### `π` is transcendental -/

theorem pi_not_mem_Qbar : (Real.pi : ℂ) ∉ KZ.Qbar := fun h =>
  inv_pi_not_mem (qbar_mem_periodRing (inv_mem h))

/-- There is a valuation ring of `ℂ` which contains `ℚ̄[π]` and has `π` in its maximal ideal. -/
theorem exists_valuationSubring : ∃ O : ValuationSubring ℂ,
    (∀ q : Polynomial KZ.Qbar, Polynomial.aeval (Real.pi : ℂ) q ∈ O) ∧
      (Real.pi : ℂ) ∈ O.nonunits := by
  let ev : Polynomial KZ.Qbar →ₐ[KZ.Qbar] ℂ := Polynomial.aeval (Real.pi : ℂ)
  let A₀ : Subring ℂ := ev.toRingHom.range
  have hπ : (Real.pi : ℂ) ∈ A₀ := ⟨Polynomial.X, Polynomial.aeval_X _⟩
  let I : Ideal A₀ := Ideal.span {⟨(Real.pi : ℂ), hπ⟩}
  have hI : I ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton'] at htop
    obtain ⟨⟨-, ⟨q, rfl⟩⟩, hq⟩ := htop
    have hq' : ev q * (Real.pi : ℂ) = 1 := congrArg Subtype.val hq
    have h1 : ev (q * Polynomial.X - 1) = 0 := by
      rw [map_sub, map_mul, map_one]
      simp only [ev, Polynomial.aeval_X] at hq' ⊢
      rw [hq', sub_self]
    have h2 : q * Polynomial.X - 1 ≠ 0 := fun h => by
      have := congrArg (Polynomial.eval 0) h
      simp at this
    have h3 : IsAlgebraic KZ.Qbar (Real.pi : ℂ) := ⟨_, h2, h1⟩
    have h4 : IsAlgebraic ℚ (Real.pi : ℂ) := h3.restrictScalars ℚ
    exact pi_not_mem_Qbar (mem_algebraicClosure_iff.2 h4)
  obtain ⟨O, hO, hO'⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  exact ⟨O, fun q => hO ⟨q, rfl⟩, hO' ⟨⟨_, hπ⟩, Ideal.subset_span rfl, rfl⟩⟩

/-! ### The specialisation `π ↦ 0` -/

/-- If a non-zero complex polynomial `f` satisfies `Λ(f^m) = 0` for `m ≥ m₀`, where
`Λ(x^s) = u s + π (q s)(π)`, then some non-zero polynomial over `ℚ̄` satisfies the same equations with
`π = 0`. -/
theorem exists_reduction {τ : Type*} (u : (τ →₀ ℕ) → KZ.Qbar)
    (q : (τ →₀ ℕ) → Polynomial KZ.Qbar) {f : MvPolynomial τ ℂ} (hf : f ≠ 0) (m₀ : ℕ)
    (hv : ∀ m ≥ m₀, func (fun s => (u s : ℂ) + Real.pi * Polynomial.aeval (Real.pi : ℂ) (q s))
      (f ^ m) = 0) :
    ∃ f' : MvPolynomial τ KZ.Qbar, f' ≠ 0 ∧ ∀ m ≥ m₀, func u (f' ^ m) = 0 := by
  classical
  obtain ⟨O, hO, hπ⟩ := exists_valuationSubring
  -- divide by a coefficient of least valuation
  obtain ⟨β, hβ, hmax⟩ := f.support.exists_max_image
    (fun s => O.valuation (AddMonoidAlgebra.coeff f s)) (support_nonempty.2 hf)
  set c₀ := AddMonoidAlgebra.coeff f β with hc₀
  have hc0 : c₀ ≠ 0 := mem_support_iff.1 hβ
  have hint : ∀ s, c₀⁻¹ * AddMonoidAlgebra.coeff f s ∈ O := by
    intro s
    by_cases hs : s ∈ f.support
    · rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
      have hv0 : O.valuation c₀ ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 hv0), mul_one]
      exact hmax s hs
    · rw [notMem_support_iff.1 hs, mul_zero]; exact O.zero_mem
  let f₂ : MvPolynomial τ O := ∑ s ∈ f.support, monomial s ⟨_, hint s⟩
  have hf₂c : AddMonoidAlgebra.coeff f₂ β = 1 := by
    simp only [f₂, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' f.support β, ite_eq_left hβ]
    exact Subtype.ext (inv_mul_cancel₀ hc0)
  have hf₂ : map O.subtype f₂ = C c₀⁻¹ * f := by
    conv_rhs => rw [f.as_sum, Finset.mul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_monomial, C_mul_monomial]; rfl
  -- the homomorphisms `ℚ̄[π] → O → k`
  let j : Polynomial KZ.Qbar →+* O :=
    (Polynomial.aeval (Real.pi : ℂ) : Polynomial KZ.Qbar →ₐ[KZ.Qbar] ℂ).toRingHom.codRestrict O hO
  have hj : ∀ p, O.subtype (j p) = Polynomial.aeval (Real.pi : ℂ) p := fun p => rfl
  let res := IsLocalRing.residue O
  have hres : res (j Polynomial.X) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal] at hπ
    obtain ⟨h1, h2⟩ := hπ
    have h3 : j Polynomial.X = ⟨(Real.pi : ℂ), h1⟩ :=
      Subtype.ext (Polynomial.aeval_X (Real.pi : ℂ))
    rw [h3]; exact h2
  let ψ : KZ.Qbar →+* IsLocalRing.ResidueField O := (res.comp j).comp Polynomial.C
  let f₃ := map res f₂
  have hf₃ : ∀ m ≥ m₀, func (fun s => ψ (u s)) (f₃ ^ m) = 0 := by
    intro m hm
    have h1 : func (fun s => j (Polynomial.C (u s) + Polynomial.X * q s)) (f₂ ^ m) = 0 := by
      apply O.subtype_injective
      rw [← func_map, map_zero, map_pow, hf₂, mul_pow, ← C_pow, func_C_mul]
      have h2 := hv m hm
      refine mul_eq_zero_of_right _ ?_
      rw [← h2]
      congr 1
      funext s
      rw [hj, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    have h2 := congrArg res h1
    rw [← func_map, map_zero, map_pow] at h2
    rw [← h2]
    congr 1
    funext s
    rw [map_add, map_add, map_mul, map_mul, hres, zero_mul, add_zero]
    rfl
  have hf₃c : AddMonoidAlgebra.coeff f₃ β = 1 := by
    rw [coeff_map, hf₂c, map_one]
  -- the generic polynomial with the support of `f₃`
  let S := f₃.support
  let G : MvPolynomial τ (MvPolynomial S KZ.Qbar) := ∑ s : S, monomial (s : τ →₀ ℕ) (X s)
  let c : S → IsLocalRing.ResidueField O := fun s => AddMonoidAlgebra.coeff f₃ s
  have hβS : β ∈ S := mem_support_iff.2 (by rw [hf₃c]; exact one_ne_zero)
  have hGf : map (eval₂Hom ψ c) G = f₃ := by
    simp only [G, map_sum, map_monomial, eval₂Hom_X', c]
    rw [Finset.sum_coe_sort S fun s => monomial s (AddMonoidAlgebra.coeff f₃ s)]
    exact f₃.as_sum.symm
  have : IsAlgClosed KZ.Qbar := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨y, hy1, hy2⟩ := exists_point_descent ψ
    (fun m : ℕ => func (fun s => (C (u s) : MvPolynomial S KZ.Qbar)) (G ^ (m₀ + m)))
    (X ⟨β, hβS⟩) c (fun m => by
      rw [← func_map, map_pow, hGf, ← hf₃ (m₀ + m) (Nat.le_add_right _ _)]
      congr 1
      funext s
      exact eval₂Hom_C _ _ _) (by
      rw [eval₂Hom_X']
      change AddMonoidAlgebra.coeff f₃ β ≠ 0
      rw [hf₃c]; exact one_ne_zero)
  refine ⟨map (eval y) G, fun h0 => hy2 ?_, fun m hm => ?_⟩
  · have h1 : AddMonoidAlgebra.coeff (map (eval y) G) β = y ⟨β, hβS⟩ := by
      simp only [G, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single ⟨β, hβS⟩]
      · exact ite_eq_left rfl
      · exact fun s _ hs => ite_eq_right fun h => hs (Subtype.ext h)
      · simp
    rw [eval_X, ← h1, h0]; rfl
  · have h1 := hy1 (m - m₀)
    rw [Nat.add_sub_cancel' hm, ← func_map, map_pow] at h1
    simpa only [eval_C] using h1

/-! ### The theorem -/

/-- A finite union of polytopes with non-empty interior and algebraic vertices. -/
def IsAlgPolytopeUnion {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  A.Nonempty ∧ ∃ (k : ℕ) (V : Fin k → Finset (Fin n → ℝ)),
    (∀ i, ∀ v ∈ V i, ∀ j, IsAlgebraic ℚ (v j)) ∧
    (∀ i, (interior (convexHull ℝ (V i : Set (Fin n → ℝ)))).Nonempty) ∧
    A = ⋃ i, convexHull ℝ (V i : Set (Fin n → ℝ))

theorem IsAlgPolytopeUnion.isPolytopeUnion {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsAlgPolytopeUnion A) : IsPolytopeUnion A := by
  obtain ⟨h1, k, V, -, h2, h3⟩ := hA
  exact ⟨h1, k, V, h2, h3⟩

theorem continuous_monomial {n : ℕ} (s : Fin n →₀ ℕ) :
    Continuous fun x : Fin n → ℝ => ∏ i, (x i : ℂ) ^ s i := by fun_prop

/-- **Paper, `thm:disc`.** Let `μ₀` be given by the density `h ∈ ℚ̄[x]` on a finite union `A` of
polytopes with algebraic vertices, with `μ₀(ℝⁿ) = ∫_A h ≠ 0`. Let `μ₁ = g ν` be a compactly supported
complex measure (`ν` a positive measure, `g ∈ L¹(ν)`) all of whose moments lie in `π ℚ̄[π]`. If
`f ∈ ℂ[x]` and `∫ f^m d(μ₀ + μ₁) = 0` for all large `m`, then `f = 0`. -/
theorem theorem_disc {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAlgPolytopeUnion A)
    (h : MvPolynomial (Fin n) ℂ) (hh : ∀ s, h.coeff s ∈ KZ.Qbar) (h0 : ∫ x in A, evR h x ≠ 0)
    (ν : Measure (Fin n → ℝ)) (hν : ∃ K, IsCompact K ∧ ν Kᶜ = 0)
    (g : (Fin n → ℝ) → ℂ) (hg : Integrable g ν)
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
  have hi₁ : ∀ s : Fin n →₀ ℕ, Integrable (fun x => (∏ i, (x i : ℂ) ^ s i) * g x) ν := fun s => by
    obtain ⟨K, hK, hK0⟩ := hν
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_monomial s).continuousOn
    refine hg.bdd_mul (c := B) (continuous_monomial s).aestronglyMeasurable ?_
    have : ∀ᵐ x ∂ν, x ∈ K := by rw [ae_iff]; exact hK0
    filter_upwards [this] with x hx using hB x hx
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
