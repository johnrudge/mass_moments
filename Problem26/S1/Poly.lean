module

public import Problem26.S1.Main
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import OAI.NumberTheory.Transcendence.Geo.SA.Points

/-!
# S1 for polynomials with algebraic coefficients

`f ∈ ℂ[z_1, …, z_n]` with coefficients algebraic over `ℚ`; `F z = f(z)`, `G j z = ∂_j f(z)`.

* `kd_finite_poly` (paper, Theorem 8.2): `K_D = {c | ∃ z_k, D(z_k) → 0, f(z_k) → c}` is finite.
* `lower_bound_poly` (paper, Corollary 8.3): for compact `A` disjoint from `K_D`, `D ≥ c₀ > 0` on
  `f⁻¹(A)`. The main proof uses the version `Problem26.Thimble.lowerBound_of_disjoint` instead.
-/

@[expose] public section
noncomputable section

namespace Problem26.S1

open OAI.NumberTheory.Transcendence Set Filter Topology Geo MvPolynomial

variable {n : ℕ}

/-- Polynomials are holomorphic with partial derivatives `pderiv`. -/
theorem hasPartials_poly (f : MvPolynomial (Fin n) ℂ) :
    HasPartials (fun z => eval z f) (fun j z => eval z (pderiv j f)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro z
    simp only [pderiv_C, eval_C, map_zero]
    convert hasFDerivAt_const (𝕜 := ℂ) a z using 1
    ext v; simp
  | add p q hp hq =>
    intro z
    convert (hp z).add (hq z) using 1
    · funext w; simp
    · ext v; simp [add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    intro z
    have hX : HasFDerivAt (fun z : Fin n → ℂ => z i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) z := hasFDerivAt_apply i z
    have h := (hp z).mul hX
    simp only [eval_mul, eval_X]
    refine h.congr_fderiv ?_
    ext v
    simp only [pderiv_mul, pderiv_X, eval_add, eval_mul, eval_X, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · simp [Pi.single_apply]

lemma isAlgebraic_coeff_pderiv {f : MvPolynomial (Fin n) ℂ} (hf : ∀ d, IsAlgebraic ℚ (f.coeff d))
    (j : Fin n) (d : Fin n →₀ ℕ) : IsAlgebraic ℚ ((pderiv j f).coeff d) := by
  simp only [MvPolynomial.coeff_pderiv]
  have h : ((d j : ℂ) + 1) = ((d j + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h]
  exact (hf _).mul (isAlgebraic_natCast _)

lemma sa_eval_poly {f : MvPolynomial (Fin n) ℂ} (hf : ∀ d, IsAlgebraic ℚ (f.coeff d)) :
    SA ∅ (fun z : Fin n → ℂ => eval z f) :=
  SA.mv_eval f SA.self fun d => SA.complex_alg (hf d)

/-- `K_D` for a polynomial `f`. -/
abbrev KDpoly (f : MvPolynomial (Fin n) ℂ) : Set ℂ :=
  KD (fun z => eval z f) (fun j z => eval z (pderiv j f))

/-- **S1 (polynomial form)**: `K_D` is finite (paper, Theorem 8.2). -/
theorem kd_finite_poly (f : MvPolynomial (Fin n) ℂ) (hf : ∀ d, IsAlgebraic ℚ (f.coeff d)) :
    (KDpoly f).Finite :=
  kd_finite (hasPartials_poly f) (fun j => MvPolynomial.continuous_eval _) (sa_eval_poly hf)
    (fun j => sa_eval_poly (isAlgebraic_coeff_pderiv hf j))

/-- `D` is bounded below on `f⁻¹(A)` (paper, Corollary 8.3). -/
theorem lower_bound_poly (f : MvPolynomial (Fin n) ℂ) {A : Set ℂ} (hA : IsCompact A)
    (hAK : Disjoint A (KDpoly f)) :
    ∃ c₀ > 0, ∀ z, eval z f ∈ A → c₀ ≤ Dfun (fun j z => eval z (pderiv j f)) z :=
  lower_bound _ _ hA hAK

end Problem26.S1
