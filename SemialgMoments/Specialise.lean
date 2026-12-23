module

public import Problem26.KZPeriods
public import Problem26.QbarReduction
public import SemialgMoments.PolyDefs

/-!
# Specialisation to algebraic numbers

* `exists_qbar_point`: a system of polynomial equations and finitely many inequations over `ℚ`, in
  finitely many unknowns, which has a complex solution has one with coordinates in `ℚ̄`.
* `momentPoly G H m`: the moment `M_m` of polynomials `G i`, `H i` whose coefficients are
  polynomials over `ℚ` in unknowns `σ`; `aeval_momentPoly` evaluates it.
* `exists_generic`: all complex `f i`, `h i` arise from such `G i`, `H i` at a complex point.
* `genPoly S v`: the polynomial with support in `S` and coefficients the unknowns `v s`.
-/

open MvPolynomial MeasureTheory Problem26

@[expose] public section

namespace SemialgMoments

/-- **Specialisation.** If polynomial equations (arbitrarily many) and inequations (finitely many)
over `ℚ` in finitely many unknowns have a common complex solution, they have one in `ℚ̄`. -/
theorem exists_qbar_point {σ ι κ : Type*} [Finite σ] [Finite κ] (eqs : ι → MvPolynomial σ ℚ)
    (neqs : κ → MvPolynomial σ ℚ)
    (h : ∃ x : σ → ℂ, (∀ i, aeval x (eqs i) = 0) ∧ ∀ k, aeval x (neqs k) ≠ 0) :
    ∃ x : σ → ℂ, (∀ s, x s ∈ KZ.Qbar) ∧ (∀ i, aeval x (eqs i) = 0) ∧
      ∀ k, aeval x (neqs k) ≠ 0 := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨x, hx, hx'⟩ := h
  let j : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial (Option σ) ℚ := rename some
  let e : MvPolynomial (Option σ) ℚ := X none * j (∏ k, neqs k) - 1
  let I : Ideal (MvPolynomial (Option σ) ℚ) := Ideal.span ({e} ∪ Set.range fun i => j (eqs i))
  have hP : aeval x (∏ k, neqs k) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hx' k
  let x' : Option σ → ℂ := fun o => o.elim (aeval x (∏ k, neqs k))⁻¹ x
  have hj : ∀ p, aeval x' (j p) = aeval x p := fun p => by
    simp only [j, aeval_rename]; rfl
  have hI : I ≠ ⊤ := by
    intro htop
    have hle : I ≤ RingHom.ker (aeval x' : MvPolynomial (Option σ) ℚ →ₐ[ℚ] ℂ) := by
      rw [Ideal.span_le]
      rintro p (hp | ⟨i, rfl⟩)
      · rw [Set.mem_singleton_iff] at hp
        subst hp
        have h1 : aeval x' (X none : MvPolynomial (Option σ) ℚ) = (aeval x (∏ k, neqs k))⁻¹ := by
          rw [aeval_X]; rfl
        change aeval x' e = 0
        rw [map_sub, map_mul, hj, h1, inv_mul_cancel₀ hP, map_one, sub_self]
      · change aeval x' (j (eqs i)) = 0
        rw [hj, hx]
    have h1 : (1 : MvPolynomial (Option σ) ℚ) ∈ I := htop ▸ Submodule.mem_top
    have := hle h1
    simp at this
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hI
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  have hyI : ∀ p ∈ I, aeval (fun o => (y o : ℂ)) p = 0 := by
    intro p hp
    have h1 : aeval y p = 0 := (mem_vanishingIdeal_singleton_iff y p).mp (hy ▸ hIJ hp)
    have h2 := congrArg K.val h1
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h2
    exact h2
  have hj' : ∀ p, aeval (fun o => (y o : ℂ)) (j p) = aeval (fun s => (y (some s) : ℂ)) p :=
    fun p => by simp only [j, aeval_rename]; rfl
  refine ⟨fun s => y (some s), fun s => (y (some s)).2, fun i => ?_, fun k hk => ?_⟩
  · rw [← hj']; exact hyI _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
  · have h1 := hyI e (Ideal.subset_span (Or.inl rfl))
    rw [map_sub, map_mul, hj', map_prod, Finset.prod_eq_zero (Finset.mem_univ k) hk] at h1
    simp at h1

/-- Polynomials over `ℚ` take values in `ℚ̄` at points of `ℚ̄`. -/
theorem aeval_mem_Qbar {σ : Type*} {x : σ → ℂ} (hx : ∀ s, x s ∈ KZ.Qbar) (p : MvPolynomial σ ℚ) :
    aeval x p ∈ KZ.Qbar := by
  have h : aeval x p = KZ.Qbar.val (aeval (fun s => (⟨x s, hx s⟩ : KZ.Qbar)) p) := by
    rw [← AlgHom.comp_apply, comp_aeval]; rfl
  rw [h]; exact (aeval (fun s => (⟨x s, hx s⟩ : KZ.Qbar)) p).2

/-! ### Generic polynomials -/

/-- The value at `x` of the unknown coefficients of `G`. -/
noncomputable def specialise {σ τ : Type*} (x : σ → ℂ) (G : MvPolynomial τ (MvPolynomial σ ℚ)) :
    MvPolynomial τ ℂ :=
  map ((aeval x : MvPolynomial σ ℚ →ₐ[ℚ] ℂ) : MvPolynomial σ ℚ →+* ℂ) G

theorem coeff_specialise {σ τ : Type*} (x : σ → ℂ) (G : MvPolynomial τ (MvPolynomial σ ℚ))
    (s : τ →₀ ℕ) : (specialise x G).coeff s = aeval x (G.coeff s) := coeff_map _ _ _

/-- The polynomial over the ring of unknowns with support in `S` and coefficients `X (v s)`. -/
noncomputable def genPoly {σ τ : Type*} (S : Finset (τ →₀ ℕ)) (v : S → σ) :
    MvPolynomial τ (MvPolynomial σ ℚ) := ∑ s : S, monomial (s : τ →₀ ℕ) (X (v s))

theorem specialise_genPoly {σ τ : Type*} (S : Finset (τ →₀ ℕ)) (v : S → σ) (x : σ → ℂ) :
    specialise x (genPoly S v) = ∑ s : S, monomial (s : τ →₀ ℕ) (x (v s)) := by
  simp [specialise, genPoly, map_sum, map_monomial]

theorem specialise_genPoly_eq {σ τ : Type*} {S : Finset (τ →₀ ℕ)} {v : S → σ} {x : σ → ℂ}
    {f : MvPolynomial τ ℂ} (hS : f.support ⊆ S) (hx : ∀ s, x (v s) = f.coeff s) :
    specialise x (genPoly S v) = f := by
  classical
  rw [specialise_genPoly]
  simp_rw [hx]
  rw [Finset.sum_coe_sort S fun s => monomial s (f.coeff s)]
  conv_rhs => rw [f.as_sum]
  refine (Finset.sum_subset hS fun s _ hs => ?_).symm
  rw [notMem_support_iff.1 hs, monomial_zero]

/-- The moment `M_m` as a polynomial over `ℚ` in the unknowns. -/
noncomputable def momentPoly {σ : Type*} {r : ℕ} {n : Fin r → ℕ}
    (G H : ∀ i, MvPolynomial (Fin (n i)) (MvPolynomial σ ℚ)) (m : ℕ) : MvPolynomial σ ℚ :=
  ∑ i, Qbar.cubeIntA (G i ^ m * H i)

theorem integral_evR {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    ∫ x in Set.Icc (0 : Fin n → ℝ) 1, evR p x = Qbar.cubeIntC p :=
  Qbar.integral_eval_eq_cubeIntC p

theorem polyMoment_eq_cubeIntC {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (m : ℕ) : polyMoment f h m = ∑ i, Qbar.cubeIntC (f i ^ m * h i) := by
  simp only [polyMoment, ← integral_evR, evR, map_mul, map_pow]

/-- The moments of specialised polynomials are the values of `momentPoly`. -/
theorem aeval_momentPoly {σ : Type*} {r : ℕ} {n : Fin r → ℕ}
    (G H : ∀ i, MvPolynomial (Fin (n i)) (MvPolynomial σ ℚ)) (x : σ → ℂ) (m : ℕ) :
    aeval x (momentPoly G H m) =
      polyMoment (fun i => specialise x (G i)) (fun i => specialise x (H i)) m := by
  simp only [polyMoment_eq_cubeIntC, momentPoly, map_sum, specialise, ← map_pow, ← map_mul,
    Qbar.cubeIntC_map]

/-- Any `f i`, `h i` are specialisations of polynomials with finitely many unknown coefficients. -/
theorem exists_generic {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ) :
    ∃ (σ : Type) (_ : Finite σ) (G H : ∀ i, MvPolynomial (Fin (n i)) (MvPolynomial σ ℚ))
      (x : σ → ℂ), (∀ i, specialise x (G i) = f i) ∧ ∀ i, specialise x (H i) = h i := by
  refine ⟨(Σ i, (f i).support) ⊕ (Σ i, (h i).support), inferInstance,
    fun i => genPoly (f i).support fun s => Sum.inl ⟨i, s⟩,
    fun i => genPoly (h i).support fun s => Sum.inr ⟨i, s⟩,
    Sum.elim (fun s => (f s.1).coeff s.2) (fun s => (h s.1).coeff s.2), fun i => ?_, fun i => ?_⟩
  · exact specialise_genPoly_eq subset_rfl fun s => rfl
  · exact specialise_genPoly_eq subset_rfl fun s => rfl

end SemialgMoments

end
