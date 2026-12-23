module

public import SemialgMoments.Disc
public import SemialgMoments.AlgPoly

/-!
# Specialisation with coefficients in `ℚ̄` (paper, Lemma `lem:spec`, for the proof of `thm:weights`)

* `weights_exists_point`: the specialisation lemma for equations and inequations over `ℚ̄`.
* `weights_exists_point_algebraic`: the same, keeping the algebraicity of a power series.
* `weights_generic`: the numbers `L(f^m g)` and one coefficient of `f` as values of polynomials
  over `ℚ̄` in the coefficients of `f` and `g`, for a functional `L` with algebraic values on the
  monomials.
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- **Specialisation** (`lem:spec`) with `𝔽 = ℚ̄`: arbitrarily many equations and finitely many
inequations over `ℚ̄` which have a complex solution have one in `ℚ̄`. -/
theorem weights_exists_point {σ ι κ : Type*} [Finite σ] [Finite κ]
    (eqs : ι → MvPolynomial σ KZ.Qbar) (neqs : κ → MvPolynomial σ KZ.Qbar)
    (h : ∃ x : σ → ℂ, (∀ i, MvPolynomial.aeval x (eqs i) = 0) ∧
      ∀ k, MvPolynomial.aeval x (neqs k) ≠ 0) :
    ∃ x : σ → ℂ, (∀ s, x s ∈ KZ.Qbar) ∧ (∀ i, MvPolynomial.aeval x (eqs i) = 0) ∧
      ∀ k, MvPolynomial.aeval x (neqs k) ≠ 0 := by
  classical
  have := Fintype.ofFinite κ
  have : IsAlgClosed KZ.Qbar := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨x, h1, h2⟩ := h
  have h3 : MvPolynomial.aeval x (∏ k, neqs k) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => h2 k
  obtain ⟨y, hy1, hy2⟩ := exists_point_descent (algebraMap KZ.Qbar ℂ) eqs (∏ k, neqs k) x h1 h3
  have key : ∀ p : MvPolynomial σ KZ.Qbar, MvPolynomial.aeval (fun s => (y s : ℂ)) p =
      algebraMap KZ.Qbar ℂ (MvPolynomial.eval y p) := fun p => by
    have := MvPolynomial.aeval_algebraMap_apply (A := KZ.Qbar) ℂ y p
    rw [MvPolynomial.aeval_eq_eval] at this
    exact this
  refine ⟨fun s => y s, fun s => (y s).2, fun i => by rw [key, hy1, map_zero], fun k hk => hy2 ?_⟩
  rw [key, map_eq_zero_iff _ (algebraMap KZ.Qbar ℂ).injective] at hk
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) hk

/-- The specialisation lemma with an algebraic generating function: `G_x = Σ_m M_m(x) t^m`. -/
theorem weights_exists_point_algebraic {σ ι κ : Type*} [Finite σ] [Finite κ]
    (M : ℕ → MvPolynomial σ KZ.Qbar) (eqs : ι → MvPolynomial σ KZ.Qbar) (neqs : κ → MvPolynomial σ KZ.Qbar)
    {x : σ → ℂ} (h1 : ∀ i, MvPolynomial.aeval x (eqs i) = 0)
    (h2 : ∀ k, MvPolynomial.aeval x (neqs k) ≠ 0)
    (h3 : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => MvPolynomial.aeval x (M m))) :
    ∃ y : σ → ℂ, (∀ s, y s ∈ KZ.Qbar) ∧ (∀ i, MvPolynomial.aeval y (eqs i) = 0) ∧
      (∀ k, MvPolynomial.aeval y (neqs k) ≠ 0) ∧
      IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => MvPolynomial.aeval y (M m)) := by
  classical
  obtain ⟨P, hP, hPG⟩ := h3
  obtain ⟨j₀, hj₀⟩ : ∃ j, P.coeff j ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hP (Polynomial.ext (by simpa using hcon))
  obtain ⟨k₀, hk₀⟩ : ∃ k, (P.coeff j₀).coeff k ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hj₀ (Polynomial.ext (by simpa using hcon))
  set n := P.natDegree + 1 with hn
  set D := (Finset.range n).sup (fun j => (P.coeff j).natDegree) + 1 with hD
  have hj₀n : j₀ < n := Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hj₀)
  have hDj : ∀ j < n, (P.coeff j).natDegree < D := fun j hj =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (P.coeff j).natDegree) (Finset.mem_range.2 hj))
  have hk₀D : k₀ < D := (Polynomial.le_natDegree_of_ne_zero hk₀).trans_lt (hDj j₀ hj₀n)
  let τ := σ ⊕ (Fin n × Fin D)
  let A := MvPolynomial τ KZ.Qbar
  let E : PowerSeries A := ∑ j : Fin n,
    (∑ k : Fin D, PowerSeries.C (MvPolynomial.X (Sum.inr (j, k)) : A) * PowerSeries.X ^ (k : ℕ)) *
      (PowerSeries.mk fun m => MvPolynomial.rename Sum.inl (M m)) ^ (j : ℕ)
  -- the polynomial relation attached to a point
  let rel : (τ → ℂ) → Polynomial (Polynomial ℂ) := fun y => ∑ j : Fin n,
    Polynomial.C (∑ k : Fin D, Polynomial.C (y (Sum.inr (j, k))) * Polynomial.X ^ (k : ℕ)) *
      Polynomial.X ^ (j : ℕ)
  have hmap : ∀ y : τ → ℂ, PowerSeries.map (MvPolynomial.aeval y : A →ₐ[KZ.Qbar] ℂ).toRingHom E =
      Polynomial.aeval (PowerSeries.mk fun m => MvPolynomial.aeval (y ∘ Sum.inl) (M m)) (rel y) := by
    intro y
    have e1 : PowerSeries.map (MvPolynomial.aeval y : A →ₐ[KZ.Qbar] ℂ).toRingHom
        (PowerSeries.mk fun m => MvPolynomial.rename Sum.inl (M m)) =
        PowerSeries.mk fun m => MvPolynomial.aeval (y ∘ Sum.inl) (M m) := by
      ext m
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact MvPolynomial.aeval_rename _ _ _
    simp only [E, rel, map_sum, map_mul, map_pow, e1, PowerSeries.map_C, PowerSeries.map_X,
      Polynomial.aeval_C, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply']
    simp
  have hrelc : ∀ y (j : Fin n) (k : Fin D), ((rel y).coeff j).coeff k = y (Sum.inr (j, k)) := by
    intro y j k
    simp only [rel, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k]
      · exact ite_eq_left rfl
      · exact fun b _ hb => ite_eq_right fun h => hb (Fin.ext h).symm
      · simp
    · intro b _ hb
      rw [ite_eq_right fun h => hb (Fin.ext h).symm, Polynomial.coeff_zero]
    · simp
  let x' : τ → ℂ := Sum.elim x fun p => (P.coeff p.1).coeff p.2
  have hrelx : rel x' = P := by
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [rel, x', Sum.elim_inr]
    rw [← hn, ← Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (P.coeff j) * Polynomial.X ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    conv_rhs => rw [(P.coeff j).as_sum_range' D (hDj j j.2)]
    rw [← Fin.sum_univ_eq_sum_range (fun k => Polynomial.monomial k ((P.coeff j).coeff k))]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.C_mul_X_pow_eq_monomial]
  obtain ⟨y, hyQ, hy1, hy2⟩ := weights_exists_point (σ := τ)
    (Sum.elim (fun i => MvPolynomial.rename Sum.inl (eqs i)) fun m => PowerSeries.coeff m E)
    (fun o : Option κ => o.elim (MvPolynomial.X (Sum.inr (⟨j₀, hj₀n⟩, ⟨k₀, hk₀D⟩)))
      fun k => MvPolynomial.rename Sum.inl (neqs k)) ⟨x', by
        rintro (i | m)
        · rw [Sum.elim_inl, MvPolynomial.aeval_rename]; exact h1 i
        · have := congrArg (PowerSeries.coeff m) (hmap x')
          rw [PowerSeries.coeff_map, hrelx] at this
          exact this.trans (by
            have h0 : x' ∘ Sum.inl = x := rfl
            rw [h0, hPG, map_zero]), by
        rintro (_ | k)
        · simpa [x'] using hk₀
        · simp only [Option.elim]; rw [MvPolynomial.aeval_rename]; exact h2 k⟩
  refine ⟨y ∘ Sum.inl, fun s => hyQ _, fun i => ?_, fun k => ?_, rel y, fun h => ?_, ?_⟩
  · have := hy1 (Sum.inl i); rwa [Sum.elim_inl, MvPolynomial.aeval_rename] at this
  · have := hy2 (some k); simp only [Option.elim] at this; rwa [MvPolynomial.aeval_rename] at this
  · have h4 := hrelc y ⟨j₀, hj₀n⟩ ⟨k₀, hk₀D⟩
    rw [h] at h4
    have h5 := hy2 none
    simp only [Option.elim, MvPolynomial.aeval_X] at h5
    exact h5 (by simpa using h4.symm)
  · rw [← hmap]
    ext m
    rw [PowerSeries.coeff_map, map_zero]
    exact hy1 (Sum.inr m)

/-- The numbers `L(f^m g)`, where `L(x^s) = u s ∈ ℚ̄`, and the coefficient of `f` at `s` are the
values at some `x` of polynomials `P m`, `c` over `ℚ̄`, whose values at algebraic points arise in the
same way from polynomials `f'`, `g'` with algebraic coefficients. -/
theorem weights_generic {n : ℕ} (u : (Fin n →₀ ℕ) → KZ.Qbar) (f g : MvPolynomial (Fin n) ℂ)
    (s : Fin n →₀ ℕ) :
    ∃ (σ : Type) (_ : Finite σ) (P : ℕ → MvPolynomial σ KZ.Qbar) (c : MvPolynomial σ KZ.Qbar)
      (x : σ → ℂ),
      (∀ m, MvPolynomial.aeval x (P m) = func (fun s => (u s : ℂ)) (f ^ m * g)) ∧
      MvPolynomial.aeval x c = AddMonoidAlgebra.coeff f s ∧
      ∀ y : σ → ℂ, (∀ t, y t ∈ KZ.Qbar) → ∃ f' g' : MvPolynomial (Fin n) ℂ,
        (∀ t, AddMonoidAlgebra.coeff f' t ∈ KZ.Qbar) ∧ (∀ t, AddMonoidAlgebra.coeff g' t ∈ KZ.Qbar) ∧
        MvPolynomial.aeval y c = AddMonoidAlgebra.coeff f' s ∧
        ∀ m, MvPolynomial.aeval y (P m) = func (fun s => (u s : ℂ)) (f' ^ m * g') := by
  classical
  let σ := f.support ⊕ g.support
  let G : MvPolynomial (Fin n) (MvPolynomial σ KZ.Qbar) :=
    ∑ t : f.support, MvPolynomial.monomial (t : Fin n →₀ ℕ) (MvPolynomial.X (Sum.inl t))
  let H : MvPolynomial (Fin n) (MvPolynomial σ KZ.Qbar) :=
    ∑ t : g.support, MvPolynomial.monomial (t : Fin n →₀ ℕ) (MvPolynomial.X (Sum.inr t))
  let sp : (σ → ℂ) → MvPolynomial σ KZ.Qbar →+* ℂ := fun y =>
    (MvPolynomial.aeval y : MvPolynomial σ KZ.Qbar →ₐ[KZ.Qbar] ℂ).toRingHom
  have hP : ∀ (y : σ → ℂ) (m : ℕ),
      MvPolynomial.aeval y (func (fun s => (MvPolynomial.C (u s) : MvPolynomial σ KZ.Qbar))
        (G ^ m * H)) =
      func (fun s => (u s : ℂ)) (MvPolynomial.map (sp y) G ^ m * MvPolynomial.map (sp y) H) := by
    intro y m
    have h1 := func_map (sp y) (fun s => (MvPolynomial.C (u s) : MvPolynomial σ KZ.Qbar))
      (G ^ m * H)
    rw [map_mul, map_pow] at h1
    refine Eq.trans h1.symm ?_
    congr 1
    funext s
    exact MvPolynomial.aeval_C _ _
  let x : σ → ℂ := Sum.elim (fun t => AddMonoidAlgebra.coeff f t) (fun t => AddMonoidAlgebra.coeff g t)
  have hGx : MvPolynomial.map (sp x) G = f := by
    simp only [G, map_sum, MvPolynomial.map_monomial]
    have : ∀ t : f.support, sp x (MvPolynomial.X (Sum.inl t)) = AddMonoidAlgebra.coeff f t := fun t =>
      MvPolynomial.aeval_X _ _
    simp only [this]
    rw [Finset.sum_coe_sort f.support fun t => MvPolynomial.monomial t (AddMonoidAlgebra.coeff f t)]
    exact f.as_sum.symm
  have hHx : MvPolynomial.map (sp x) H = g := by
    simp only [H, map_sum, MvPolynomial.map_monomial]
    have : ∀ t : g.support, sp x (MvPolynomial.X (Sum.inr t)) = AddMonoidAlgebra.coeff g t := fun t =>
      MvPolynomial.aeval_X _ _
    simp only [this]
    rw [Finset.sum_coe_sort g.support fun t => MvPolynomial.monomial t (AddMonoidAlgebra.coeff g t)]
    exact g.as_sum.symm
  have hval : ∀ y : σ → ℂ, (∀ t, y t ∈ KZ.Qbar) → ∀ p : MvPolynomial σ KZ.Qbar,
      MvPolynomial.aeval y p ∈ KZ.Qbar := by
    intro y hy p
    have h1 := MvPolynomial.aeval_algebraMap_apply (A := KZ.Qbar) ℂ (fun t => ⟨y t, hy t⟩) p
    exact h1 ▸ (MvPolynomial.aeval (fun t => (⟨y t, hy t⟩ : KZ.Qbar)) p).2
  refine ⟨σ, inferInstance, fun m => func (fun s => MvPolynomial.C (u s)) (G ^ m * H),
    AddMonoidAlgebra.coeff G s, x, fun m => by rw [hP, hGx, hHx], ?_, fun y hy => ⟨MvPolynomial.map (sp y) G,
      MvPolynomial.map (sp y) H, fun t => ?_, fun t => ?_, ?_, fun m => hP y m⟩⟩
  · conv_rhs => rw [← hGx, MvPolynomial.coeff_map]
    rfl
  · rw [MvPolynomial.coeff_map]; exact hval y hy _
  · rw [MvPolynomial.coeff_map]; exact hval y hy _
  · rw [MvPolynomial.coeff_map]; rfl

end SemialgMoments

end
