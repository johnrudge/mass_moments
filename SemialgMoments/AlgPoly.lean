module

public import SemialgMoments.AlgThm
public import SemialgMoments.PolyThms

/-!
# Theorem 1.9 (ii): transcendence of the generating function for polynomials

`exists_qbar_point_algebraic`: specialisation to `ℚ̄` which keeps the algebraicity of a power series.
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The specialisation lemma with an algebraic generating function: `G_x = Σ_m M_m(x) t^m`. -/
theorem exists_qbar_point_algebraic {σ ι κ : Type*} [Finite σ] [Finite κ]
    (M : ℕ → MvPolynomial σ ℚ) (eqs : ι → MvPolynomial σ ℚ) (neqs : κ → MvPolynomial σ ℚ)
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
  let A := MvPolynomial τ ℚ
  let E : PowerSeries A := ∑ j : Fin n,
    (∑ k : Fin D, PowerSeries.C (MvPolynomial.X (Sum.inr (j, k)) : A) * PowerSeries.X ^ (k : ℕ)) *
      (PowerSeries.mk fun m => MvPolynomial.rename Sum.inl (M m)) ^ (j : ℕ)
  -- the polynomial relation attached to a point
  let rel : (τ → ℂ) → Polynomial (Polynomial ℂ) := fun y => ∑ j : Fin n,
    Polynomial.C (∑ k : Fin D, Polynomial.C (y (Sum.inr (j, k))) * Polynomial.X ^ (k : ℕ)) *
      Polynomial.X ^ (j : ℕ)
  have hmap : ∀ y : τ → ℂ, PowerSeries.map (MvPolynomial.aeval y : A →ₐ[ℚ] ℂ).toRingHom E =
      Polynomial.aeval (PowerSeries.mk fun m => MvPolynomial.aeval (y ∘ Sum.inl) (M m)) (rel y) := by
    intro y
    have e1 : PowerSeries.map (MvPolynomial.aeval y : A →ₐ[ℚ] ℂ).toRingHom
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
  obtain ⟨y, hyQ, hy1, hy2⟩ := exists_qbar_point (σ := τ)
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

theorem exists_coeff_of_nonconst {n : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : ∀ c, f ≠ MvPolynomial.C c) : ∃ s, s ≠ 0 ∧ f.coeff s ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  refine hf (f.coeff 0) (MvPolynomial.ext _ _ fun s => ?_)
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · rw [h]
  · exact hcon s (Ne.symm h)

/-- **Theorem 1.9 (ii).** In the situation of Theorem 1.9, if no `f_i` is constant and some moment is
non-zero, then `Σ_m M_m t^m` is transcendental over `ℂ(t)`. -/
theorem theorem_alg_ii {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i c, f i ≠ MvPolynomial.C c) (hne : ∃ m, polyMoment f h m ≠ 0) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk (polyMoment f h)) := by
  classical
  intro halg
  obtain ⟨j, hj⟩ := hne
  obtain ⟨σ, _, G, H, x, hG, hH⟩ := exists_generic f h
  choose s hs0 hs using fun i => exists_coeff_of_nonconst (hf i)
  have hx : (fun m => MvPolynomial.aeval x (momentPoly G H m)) = polyMoment f h := by
    funext m; rw [aeval_momentPoly]; simp only [hG, hH]
  obtain ⟨y, hy, -, h2, h3⟩ := exists_qbar_point_algebraic (momentPoly G H)
    (fun e : Empty => e.elim)
    (fun k : Option (Fin r) => k.elim (momentPoly G H j) fun i => (G i).coeff (s i)) (x := x)
    (fun e => e.elim) (fun k => by
      cases k with
      | none =>
        change MvPolynomial.aeval x (momentPoly G H j) ≠ 0
        rw [congrFun hx j]; exact hj
      | some i =>
        change MvPolynomial.aeval x ((G i).coeff (s i)) ≠ 0
        rw [← coeff_specialise, hG]; exact hs i) (by rw [hx]; exact halg)
  set f' := fun i => specialise y (G i)
  set h' := fun i => specialise y (H i)
  have hf' : ∀ i s, (f' i).coeff s ∈ KZ.Qbar := fun i s => by
    simp only [f', coeff_specialise]; exact aeval_mem_Qbar hy _
  have hh' : ∀ i s, (h' i).coeff s ∈ KZ.Qbar := fun i s => by
    simp only [h', coeff_specialise]; exact aeval_mem_Qbar hy _
  have hy' : (fun m => MvPolynomial.aeval y (momentPoly G H m)) =
      (polyPair f' h' hf' hh').moment := by
    funext m; rw [aeval_momentPoly, polyPair_moment]
  have hne' : ∀ i c, f' i ≠ MvPolynomial.C c := fun i c h => by
    refine h2 (some i) ?_
    change MvPolynomial.aeval y ((G i).coeff (s i)) = 0
    rw [← coeff_specialise]
    change (f' i).coeff (s i) = 0
    rw [h]
    exact (MvPolynomial.coeff_C _ _).trans (ite_eq_right (Ne.symm (hs0 i)))
  have hnull : ∀ (i : Fin r) (a : ℂ), volume (evR (f' i) ⁻¹' {a}) = 0 := by
    intro i a
    have h4 := ae_evR_ne_zero (f := f' i - MvPolynomial.C a) (sub_ne_zero.2 (hne' i a))
    rw [ae_iff] at h4
    refine measure_mono_null (fun x hx => ?_) h4
    have hx : evR (f' i) x = a := hx
    simp only [mem_ofPred_eq, not_not]
    simp only [evR, map_sub, MvPolynomial.eval_C] at hx ⊢
    rw [hx, sub_self]
  have hmass : ∀ a, (polyPair f' h' hf' hh').mass {a} = 0 := fun a =>
    Finset.sum_eq_zero fun i _ => setIntegral_measure_zero _ (hnull i a)
  rw [hy'] at h3
  obtain ⟨S, c, h5, -, h6⟩ := theorem_alg_i _ (fun m => by
    rw [← congrFun hy' m]; exact aeval_mem_Qbar hy _) h3
  refine h2 none ?_
  change MvPolynomial.aeval y (momentPoly G H j) = 0
  rw [show MvPolynomial.aeval y (momentPoly G H j) = _ from congrFun hy' j, h6]
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨-, h7, h8⟩ := h5 a ha
  rw [hmass, sub_zero] at h8
  rw [eq_zero_of_piP h7 h8, zero_mul]

end SemialgMoments

end
