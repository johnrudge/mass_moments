module

public import SemialgMoments.PairThms
public import SemialgMoments.PolyDefs
public import SemialgMoments.Polytope
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Weights: trusted definitions (paper, §9)

`evR f x` is the value of `f ∈ ℂ[x₁,…,xₙ]` at `x ∈ ℝⁿ` (`PolyDefs`), `limsupRoot M = limsup |M_m|^{1/m}`
(`PairThms`), `IsMathieuSubspace` (`Polytope`), `piP c : c ∈ π𝒫` (`Defs`).
-/

open MeasureTheory MvPolynomial

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ### General weights -/

/-- `∫ |x^β h| dx < ∞` for all `β ∈ ℕⁿ`. -/
def WeightIntegrable {n : ℕ} (h : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ β : Fin n →₀ ℕ, Integrable fun x => (∏ i, (x i : ℂ) ^ β i) * h x

/-- `M_m = ∫ f^m g h dx`. -/
def weightMoment {n : ℕ} (h : (Fin n → ℝ) → ℂ) (f g : MvPolynomial (Fin n) ℂ) (m : ℕ) : ℂ :=
  ∫ x, evR f x ^ m * evR g x * h x

/-- `p ↦ p h` is integrable for all polynomials `p`. -/
theorem WeightIntegrable.poly {n : ℕ} {h : (Fin n → ℝ) → ℂ} (hh : WeightIntegrable h)
    (p : MvPolynomial (Fin n) ℂ) : Integrable fun x => evR p x * h x := by
  have h1 : (fun x => evR p x * h x) = fun x =>
      ∑ s ∈ p.support, AddMonoidAlgebra.coeff p s * ((∏ i, (x i : ℂ) ^ s i) * h x) := by
    funext x
    rw [evR, eval_eq', Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h1]
  exact integrable_finsetSum _ fun s _ => (hh s).const_mul _

/-- The space `{g : ∫ g h dx = 0}`. -/
def weightKernel {n : ℕ} (h : (Fin n → ℝ) → ℂ) (hh : WeightIntegrable h) :
    Submodule ℂ (MvPolynomial (Fin n) ℂ) where
  carrier := {g | ∫ x, evR g x * h x = 0}
  zero_mem' := by simp [evR]
  add_mem' := by
    intro g g' hg hg'
    rw [Set.mem_ofPred_eq] at *
    simp only [evR, map_add, add_mul] at hg hg' ⊢
    have := integral_add (hh.poly g) (hh.poly g')
    simp only [evR] at this
    rw [this, hg, hg', add_zero]
  smul_mem' := by
    intro c g hg
    rw [Set.mem_ofPred_eq] at *
    simp only [evR, smul_eval, mul_assoc] at hg ⊢
    rw [integral_const_mul, hg, mul_zero]

/-- The conclusions of `thm:weights` for the weight `h`, with `M_m = ∫ f^m g h dx`. -/
structure WeightConclusions {n : ℕ} (h : (Fin n → ℝ) → ℂ) (hh : WeightIntegrable h) : Prop where
  /-- (i) if `M_m = 0` for all large `m`, then `M_m = 0` for all `m ≥ 0` -/
  vanishing : ∀ f g : MvPolynomial (Fin n) ℂ, f ≠ 0 →
    (∃ m₀, ∀ m ≥ m₀, weightMoment h f g m = 0) → ∀ m, weightMoment h f g m = 0
  /-- (ii) if `f` is not constant and some `M_m ≠ 0`, then `Σ M_m t^m` is transcendental over `ℂ(t)` -/
  transcendental : ∀ f g : MvPolynomial (Fin n) ℂ, (∀ c, f ≠ C c) →
    (∃ m, weightMoment h f g m ≠ 0) →
      ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk (weightMoment h f g))
  /-- (iii) if some `M_m ≠ 0`, then `limsup |M_m|^{1/m} > 0` -/
  growth : ∀ f g : MvPolynomial (Fin n) ℂ, f ≠ 0 → (∃ m, weightMoment h f g m ≠ 0) →
    0 < limsupRoot (weightMoment h f g)
  /-- if `∫ f^m h dx = 0` for all large `m`, then `f = 0` -/
  eq_zero : ∀ f : MvPolynomial (Fin n) ℂ, (∃ m₀, ∀ m ≥ m₀, ∫ x, evR f x ^ m * h x = 0) → f = 0
  /-- `{g : ∫ g h dx = 0}` is a Mathieu subspace -/
  mathieu : IsMathieuSubspace (weightKernel h hh)

/-! ### Jacobi weights -/

/-- The weight `∏ x_i^{a_i-1} (1-x_i)^{b_i-1}` on the open cube `(0,1)ⁿ`, and `0` outside. -/
def jacobiWeight {n : ℕ} (a b : Fin n → ℝ) : (Fin n → ℝ) → ℂ :=
  (Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1).indicator fun x =>
    ((∏ i, x i ^ (a i - 1) * (1 - x i) ^ (b i - 1) : ℝ) : ℂ)

/-- The rising factorial `(a)_k = a (a+1) ⋯ (a+k-1)`. -/
def rising {R : Type*} [CommRing R] (a : R) (k : ℕ) : R := (ascPochhammer R k).eval a

/-- `∏_i (a_i+b_i)_N · 𝔼_{a,b}(p)` as a polynomial in `(a,b)`, for `p` of partial degree at most `N`:
the linear functional `x^k ↦ ∏_i (a_i)_{k_i} (a_i+b_i+k_i)_{N-k_i}`. (For real `a, b > 0` see
`jacobiHat_eq`.) -/
def jacobiHat {n : ℕ} (N : ℕ) (a b : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) : ℂ :=
  ∑ k ∈ p.support, AddMonoidAlgebra.coeff p k *
    ∏ i, rising (a i) (k i) * rising (a i + b i + k i) (N - k i)

/-- The set `X_d ⊆ ℂ²ⁿ`: the `(a,b)` for which some `f ≠ 0` of partial degree at most `d` has
`M̂_m(a,b,f) = 0` for all `m ≥ 1`. -/
def jacobiX (n d : ℕ) : Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
  {q | ∃ f : MvPolynomial (Fin n) ℂ, f ≠ 0 ∧ (∀ i, f.degreeOf i ≤ d) ∧
    ∀ m ≥ 1, jacobiHat (m * d) q.1 q.2 (f ^ m) = 0}

/-- The statement of `thm:generic` for the exponents `(a,b)`: if `∫_{[0,1]ⁿ} f^m ∏ x_i^{a_i-1}
(1-x_i)^{b_i-1} dx = 0` for all large `m`, then `f = 0`. -/
def JacobiStatement {n : ℕ} (a b : Fin n → ℝ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ,
    (∃ m₀, ∀ m ≥ m₀, ∫ x, evR f x ^ m * jacobiWeight a b x = 0) → f = 0

/-! ### Gamma weights -/

/-- The linear functional `L_a` on `ℂ[x₁,…,xₙ]` with `L_a(x^β) = ∏ (a_i)_{β_i}`, `a ∈ ℂⁿ`. -/
def gammaL {n : ℕ} (a : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials (Fin n) ℂ).constr ℂ fun β => ∏ i, rising (a i) (β i)

/-- The set `W_d ⊆ ℂⁿ`: the `a` for which some homogeneous `f ≠ 0` of degree `d` has
`L_a(f^m) = 0` for all `m ≥ 1`. -/
def gammaY (n d : ℕ) : Set (Fin n → ℂ) :=
  {a | ∃ f : MvPolynomial (Fin n) ℂ, f ≠ 0 ∧ f.IsHomogeneous d ∧ ∀ m ≥ 1, gammaL a (f ^ m) = 0}

end SemialgMoments

end
