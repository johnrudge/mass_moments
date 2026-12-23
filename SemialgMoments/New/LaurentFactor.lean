module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Complex.Basic

/-!
# A Weierstrass factorisation of `z^r - t A(z)` over `ℂ⟦t⟧`

`exists_factor`: `z^r - t A(z) = U(z) V(z)` in `ℂ⟦t⟧[z]` with `U` monic of degree `r`, `U ≡ z^r` and
`V ≡ 1` modulo `t`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Laurent

open PowerSeries

/-- `z^r - t A(z)` as a polynomial over `ℂ⟦t⟧`. -/
def kernelPoly (r : ℕ) (A : Polynomial ℂ) : Polynomial ℂ⟦X⟧ :=
  Polynomial.X ^ r - Polynomial.C X * A.map (C (R := ℂ))

instance isAdicComplete_max : IsAdicComplete (IsLocalRing.maximalIdeal ℂ⟦X⟧) ℂ⟦X⟧ := by
  rw [maximalIdeal_eq_span_X]; infer_instance

theorem kernelPoly_coeff (r : ℕ) (A : Polynomial ℂ) (k : ℕ) :
    (kernelPoly r A).coeff k = (if k = r then 1 else 0) - X * C (A.coeff k) := by
  simp [kernelPoly, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]

theorem constantCoeff_kernelPoly (r : ℕ) (A : Polynomial ℂ) :
    (kernelPoly r A).map (constantCoeff (R := ℂ)) = Polynomial.X ^ r := by
  ext k
  rw [Polynomial.coeff_map, kernelPoly_coeff, Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem mem_max_iff (a : ℂ⟦X⟧) : a ∈ IsLocalRing.maximalIdeal ℂ⟦X⟧ ↔ constantCoeff a = 0 := by
  rw [maximalIdeal_eq_span_X, Ideal.mem_span_singleton, X_dvd_iff]

/-- The factorisation. -/
theorem exists_factor (r : ℕ) (A : Polynomial ℂ) :
    ∃ U V : Polynomial ℂ⟦X⟧, U.Monic ∧ U.natDegree = r ∧
      U.map (constantCoeff (R := ℂ)) = Polynomial.X ^ r ∧ kernelPoly r A = U * V ∧
      V.map (constantCoeff (R := ℂ)) = 1 := by
  set F := kernelPoly r A
  set g : ℂ⟦X⟧⟦X⟧ := (F : ℂ⟦X⟧⟦X⟧)
  have hres : ∀ a : ℂ⟦X⟧, IsLocalRing.residue ℂ⟦X⟧ a = 0 ↔ constantCoeff a = 0 := fun a => by
    rw [IsLocalRing.residue_eq_zero_iff, mem_max_iff]
  have hord : (g.map (IsLocalRing.residue ℂ⟦X⟧)).order = r := by
    rw [order_eq_nat]
    constructor
    · rw [coeff_map, Polynomial.coeff_coe, Ne, hres, kernelPoly_coeff]; simp
    · intro i hi
      rw [coeff_map, Polynomial.coeff_coe, hres, kernelPoly_coeff]; simp [hi.ne]
  have hg : g.map (IsLocalRing.residue ℂ⟦X⟧) ≠ 0 := by
    intro h; rw [h, order_zero] at hord; exact ENat.top_ne_natCast r hord
  obtain ⟨f, h, H⟩ := exists_isWeierstrassFactorization hg
  have hdeg : f.natDegree = r := by
    rw [H.natDegree_eq_toNat_order_map, hord]; rfl
  have hmon := H.isDistinguishedAt.monic
  -- `h` is a polynomial
  have hdiv := Polynomial.modByMonic_add_div F f
  have H2 : (f : ℂ⟦X⟧⟦X⟧).IsWeierstrassDivisorAt (IsLocalRing.maximalIdeal ℂ⟦X⟧) :=
    H.isDistinguishedAt.isWeierstrassDivisorAt'
  have hordf : ((f : ℂ⟦X⟧⟦X⟧).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℂ⟦X⟧))).order.toNat
      = r := by
    rw [← Polynomial.polynomial_map_coe, H.isDistinguishedAt.map_eq_X_pow, hdeg,
      Polynomial.coe_pow, Polynomial.coe_X, order_X_pow]; rfl
  have h3 : (f : ℂ⟦X⟧⟦X⟧) * (h - ((F /ₘ f : Polynomial ℂ⟦X⟧) : ℂ⟦X⟧⟦X⟧)) =
      ((F %ₘ f : Polynomial ℂ⟦X⟧) : ℂ⟦X⟧⟦X⟧) := by
    have h4 := congrArg (fun p : Polynomial ℂ⟦X⟧ => (p : ℂ⟦X⟧⟦X⟧)) hdiv
    simp only [Polynomial.coe_add, Polynomial.coe_mul] at h4
    rw [mul_sub, ← H.eq_mul]
    change _ = g at h4
    linear_combination -h4
  have h5 := H2.eq_zero_of_mul_eq (by
    rw [hordf, ← hdeg]
    exact (Polynomial.degree_modByMonic_lt F hmon).trans_le
      (Polynomial.degree_le_natDegree)) h3
  have hFV : F = f * (F /ₘ f) := by
    rw [h5.2, zero_add] at hdiv; exact hdiv.symm
  have hcc : ∀ k < r, constantCoeff (f.coeff k) = 0 := fun k hk =>
    (mem_max_iff _).1 (H.isDistinguishedAt.mem (hdeg ▸ hk))
  have h6 : f.map (constantCoeff (R := ℂ)) = Polynomial.X ^ r := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    rcases lt_trichotomy k r with hk | rfl | hk
    · simp [hcc k hk, hk.ne]
    · rw [← hdeg, hmon.coeff_natDegree, map_one]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hk), map_zero]; simp [hk.ne']
  refine ⟨f, F /ₘ f, hmon, hdeg, h6, hFV, ?_⟩
  have h7 := congrArg (Polynomial.map (constantCoeff (R := ℂ))) hFV
  rw [Polynomial.map_mul, h6, constantCoeff_kernelPoly] at h7
  exact (mul_eq_left₀ (pow_ne_zero _ Polynomial.X_ne_zero)).1 h7.symm

end SemialgMoments.Laurent

end
