module

public import Problem26.KZPeriods
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Semialgebraic pairs (paper, Definition 1.1): trusted definitions

Everything here is stated with Mathlib and the Mathlib-only file `Problem26.KZPeriods`
(`KZ.Qbar`, `KZ.periodRing`, and `KZ.Domain`: semialgebraic sets over the real algebraic numbers in
disjunctive normal form).

* `SemialgSet A`: `A ⊆ ℝⁿ` is semialgebraic over the real algebraic numbers.
* `SemialgFun f`: the graph of `f : ℝⁿ → ℂ` is semialgebraic in `ℝⁿ⁺²`.
* `SemialgPair`: a semialgebraic pair `(μ, f)`, with `moment m = ∫ f^m dμ` and `mass B = μ(f ∈ B)`.
* `piP c`: `c ∈ π 𝒫`.
-/

open MeasureTheory

@[expose] public section

namespace SemialgMoments

open Problem26

/-- `A ⊆ ℝⁿ` is semialgebraic over the real algebraic numbers: a finite union of finite
intersections of sets `{P > 0}`, `{P ≤ 0}`. -/
def SemialgSet {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  ∃ region : List (List (MvPolynomial (Fin n) KZ.RealAlg × Bool)), A = KZ.Domain region

/-- `f : ℝⁿ → ℂ` is semialgebraic: its graph `{(x, Re f(x), Im f(x))}` is. -/
def SemialgFun {n : ℕ} (f : (Fin n → ℝ) → ℂ) : Prop :=
  SemialgSet {y : Fin (n + 2) → ℝ |
    y (Fin.natAdd n 0) = (f fun i => y (Fin.castAdd 2 i)).re ∧
    y (Fin.natAdd n 1) = (f fun i => y (Fin.castAdd 2 i)).im}

/-- A semialgebraic pair `(μ, f)` (paper, Definition 1.1). `ℝ⁰` is a point of mass `1`. -/
structure SemialgPair where
  /-- number of terms -/
  r : ℕ
  /-- dimensions -/
  N : Fin r → ℕ
  /-- the functions `f_i` -/
  f : ∀ i, (Fin (N i) → ℝ) → ℂ
  /-- the densities `g_i` -/
  g : ∀ i, (Fin (N i) → ℝ) → ℂ
  semialg_f : ∀ i, SemialgFun (f i)
  semialg_g : ∀ i, SemialgFun (g i)
  integrable : ∀ i (m : ℕ), Integrable (fun x => f i x ^ m * g i x)

namespace SemialgPair

/-- `M_m = ∫ f^m dμ`. -/
noncomputable def moment (P : SemialgPair) (m : ℕ) : ℂ := ∑ i, ∫ x, P.f i x ^ m * P.g i x

/-- `μ({f ∈ B})`, the value distribution. -/
noncomputable def mass (P : SemialgPair) (B : Set ℂ) : ℂ := ∑ i, ∫ x in P.f i ⁻¹' B, P.g i x

end SemialgPair

/-- `c ∈ π 𝒫`, where `𝒫 = KZ.periodRing` is the ring of Kontsevich–Zagier periods. -/
def piP (c : ℂ) : Prop := ∃ p ∈ KZ.periodRing, c = (Real.pi : ℂ) * p

end SemialgMoments

end
