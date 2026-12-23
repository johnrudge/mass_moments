module

public import SemialgMoments.New.Conseq2
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Proposition 3 (1): measures with algebraic Cauchy transform

`prop3_1`: let `ν` be a finite measure on `ℝ` with compact support which is not finitely atomic
(no finite set has full measure). If its Cauchy transform `G_ν(s) = Σ_m M_m s^{-m-1}` (as a formal
series in `s⁻¹`, written `X · Σ_m M_m X^m`) is algebraic over `ℚ̄(s)`, then all moments are
algebraic numbers and `(M_m)` is not the moment sequence of a semialgebraic pair.

Examples: the semicircle moment sequence (Catalan numbers at even indices, `semicircle_not_moment`)
and the arcsine moment sequence `CT((z + z⁻¹)^m)` (`arcsine_not_moment`).
-/

open MeasureTheory Set Filter Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments

section Measure

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {R : ℝ}

theorem integrable_of_supp (hsupp : ν (Icc (-R) R)ᶜ = 0) {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable g ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hsupp
  intro h
  exact hx (hC x h)

theorem integral_poly (hsupp : ν (Icc (-R) R)ᶜ = 0) (q : Polynomial ℂ) :
    ∫ x, q.eval (x : ℂ) ∂ν = momL (fun m => ∫ x, (x : ℂ) ^ m ∂ν) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add]
    rw [integral_add (integrable_of_supp hsupp (by fun_prop))
      (integrable_of_supp hsupp (by fun_prop)), hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, momL_C_mul_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact integral_const_mul c _

omit [IsFiniteMeasure ν] in
theorem complex_moment (m : ℕ) : ∫ x, (x : ℂ) ^ m ∂ν = ((∫ x, x ^ m ∂ν : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]; push_cast; rfl

/-- If the moments of `ν` are a finite exponential sum, `ν` is finitely atomic. -/
theorem finite_atoms_of_finsum (hsupp : ν (Icc (-R) R)ᶜ = 0) {S : Finset ℂ} {c : ℂ → ℂ}
    (h : ∀ m, ((∫ x, x ^ m ∂ν : ℝ) : ℂ) = ∑ α ∈ S, c α * α ^ m) :
    ν (↑(S.image Complex.re))ᶜ = 0 := by
  classical
  set Pr : Polynomial ℂ := ∏ α ∈ S, (Polynomial.X - Polynomial.C α)
  set q : Polynomial ℂ := Pr * Pr.map (starRingEnd ℂ)
  have hm : ∀ m, ∫ x, (x : ℂ) ^ m ∂ν = ∑ α ∈ S, c α * α ^ m := fun m => by
    rw [complex_moment, h]
  have h1 : ∫ x, q.eval (x : ℂ) ∂ν = 0 := by
    rw [integral_poly hsupp, momL_finsum hm]
    refine Finset.sum_eq_zero fun α hα => ?_
    have : Pr.eval α = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hα (by simp)
    simp [q, this]
  have h2 : ∀ x : ℝ, q.eval (x : ℂ) = ((Complex.normSq (Pr.eval (x : ℂ)) : ℝ) : ℂ) := fun x => by
    rw [Polynomial.eval_mul, Polynomial.eval_map, ← Complex.conj_ofReal x,
      Polynomial.eval₂_at_apply, Complex.conj_ofReal, Complex.mul_conj]
  simp_rw [h2, integral_complex_ofReal, Complex.ofReal_eq_zero] at h1
  have hint : Integrable (fun x : ℝ => Complex.normSq (Pr.eval (x : ℂ))) ν := by
    have := integrable_of_supp hsupp (g := fun x : ℝ => q.eval (x : ℂ)) (by fun_prop)
    simp_rw [h2] at this
    exact this.re
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x => Complex.normSq_nonneg _) hint).1 h1
  rw [Filter.EventuallyEq, ae_iff] at h3
  refine measure_mono_null (fun x hx => ?_) h3
  show ¬ Complex.normSq (Pr.eval (x : ℂ)) = 0
  rw [Complex.normSq_eq_zero]
  intro h0
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨α, hα, hxα⟩ := h0
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hxα
  refine hx (Finset.mem_coe.2 (Finset.mem_image.2 ⟨α, hα, ?_⟩))
  rw [← hxα, Complex.ofReal_re]

end Measure

/-- **Proposition 3 (1).** A compactly supported finite measure on `ℝ` which is not finitely
atomic, whose Cauchy transform `Σ_m M_m s^{-m-1}` is algebraic over `ℚ̄(s)`, has algebraic moments,
and its moment sequence is not that of a semialgebraic pair. -/
theorem prop3_1 {ν : Measure ℝ} [IsFiniteMeasure ν] {R : ℝ} (hsupp : ν (Icc (-R) R)ᶜ = 0)
    (hna : ∀ F : Finset ℝ, ν (↑F)ᶜ ≠ 0)
    (halg : IsAlgebraic (Polynomial KZ.Qbar)
      (PowerSeries.X * PowerSeries.mk fun m => ((∫ x, x ^ m ∂ν : ℝ) : ℂ))) :
    (∀ m, ((∫ x, x ^ m ∂ν : ℝ) : ℂ) ∈ KZ.Qbar) ∧
      ¬ ∃ P : SemialgPair, ∀ m, P.moment m = ((∫ x, x ^ m ∂ν : ℝ) : ℂ) := by
  have halg' := PS.alg_of_X_mul halg
  have hQ : ∀ m, ((∫ x, x ^ m ∂ν : ℝ) : ℂ) ∈ KZ.Qbar := fun m => by
    simpa using PS.coeff_mem_Qbar halg' m
  refine ⟨hQ, fun ⟨P, hP⟩ => ?_⟩
  obtain ⟨S, c, -, h⟩ := corollary_catalan hQ (PS.alg_extend halg') P hP
  exact hna _ (finite_atoms_of_finsum hsupp h)

/-! ## The semicircle law -/

/-- The moments of the semicircle law on `[-2, 2]`: `M_{2k} = Cat_k`, `M_{2k+1} = 0`. -/
def semicircleMoment (m : ℕ) : ℂ := if 2 ∣ m then (catalan (m / 2) : ℂ) else 0

open PowerSeries in
theorem semicircle_series : mk semicircleMoment = expand 2 two_ne_zero (mk fun m => (catalan m : ℂ)) := by
  ext m; rw [coeff_expand]; simp [semicircleMoment]

open PowerSeries in
theorem semicircle_algebraic : IsAlgebraic (Polynomial ℂ) (mk semicircleMoment) := by
  have h := congrArg (expand 2 two_ne_zero) catalan_eq
  rw [map_add, map_mul, map_pow, expand_X, map_one, ← semicircle_series] at h
  refine ⟨Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 - Polynomial.X + 1, fun h0 => ?_, ?_⟩
  · have := congrArg (fun p => Polynomial.coeff p 1) h0
    simp [Polynomial.coeff_X, Polynomial.coeff_one] at this
    rw [← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
    simp at this
  · simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
      PS.algebraMap_poly, Polynomial.map_X, Polynomial.coe_X]
    linear_combination h

theorem semicircleMoment_mem (m : ℕ) : semicircleMoment m ∈ KZ.Qbar := by
  unfold semicircleMoment
  split_ifs
  · exact natCast_mem _ _
  · exact zero_mem _

/-- The semicircle moment sequence is not the moment sequence of a semialgebraic pair. -/
theorem semicircle_not_moment : ¬ ∃ P : SemialgPair, ∀ m, P.moment m = semicircleMoment m := by
  classical
  rintro ⟨P, hP⟩
  obtain ⟨S, c, -, h⟩ := corollary_catalan semicircleMoment_mem semicircle_algebraic P hP
  refine catalan_not_rational (rational_of_finsum (S := S.image (· ^ 2))
    (c := fun β => ∑ α ∈ S with α ^ 2 = β, c α) fun m => ?_)
  have h1 := h (2 * m)
  simp only [semicircleMoment, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos] at h1
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image (· ^ 2)) (g := (· ^ 2))
    (fun α hα => Finset.mem_image_of_mem _ hα)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [(Finset.mem_filter.1 hα).2.symm, pow_mul]

/-! ## The arcsine law -/

/-- The arcsine moment sequence `CT((z + z⁻¹)^m)` is not the moment sequence of a semialgebraic
pair (Proposition 2). -/
theorem arcsine_not_moment : ¬ ∃ P : SemialgPair,
    ∀ m, P.moment m = ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
      LaurentPolynomial ℂ) ^ m).coeff 0 := by
  refine Laurent.prop2_not_moment _ (fun n => ?_) ⟨-1, by norm_num, ?_⟩ ⟨1, by norm_num, ?_⟩
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply]
    split_ifs <;> first | exact one_mem _ | exact zero_mem _ | (rw [add_zero]; exact one_mem _) | (rw [zero_add]; exact one_mem _) | (rw [add_zero]; exact zero_mem _) | exact add_mem (one_mem _) (one_mem _)
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply]; norm_num
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply]; norm_num

end SemialgMoments
