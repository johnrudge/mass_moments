module

public import SemialgMoments.AlgPoly
public import SemialgMoments.PolyFinite
public import SemialgMoments.LimsupAlg
public import SemialgMoments.Transc
public import SemialgMoments.Factorial
public import SemialgMoments.PolyGrowth
public import SemialgMoments.MatrixThm
public import SemialgMoments.R.Pair
public import SemialgMoments.Uniform
public import SemialgMoments.Inhom
public import SemialgMoments.Disc

/-!
# Semialgebraic functions with vanishing moments: the main theorems

The theorems of the paper, with its numbering and without auxiliary hypotheses.

Definitions needed to read the statements:
`Defs` (`SemialgSet`, `SemialgFun`, `SemialgPair`, `moment`, `mass`, `piP c : c ∈ π𝒫`),
`Problem26.KZPeriods` (`KZ.periodRing = 𝒫`, `KZ.Qbar`), `R.Pair` (`SemialgPairR`, over `ℝ`),
`PolyDefs` (`evR`, `polyMoment`), `PairThms` (`limsupRoot M = limsup |M_m|^{1/m}`, `GermIs`),
`Rational` (`IsPrincipalPart`), `Polytope` (`IsPolytopeUnion`, `momentKernel`, `IsMathieuSubspace`),
`Factorial` (`factorialL`, `IsBlockHomogeneous`), `MatrixThm` (`matMoment`),
`Inhom` (`inhomPoly p R = p(x) + R(x₁+…+x_a, y)`), `Disc` (`IsAlgPolytopeUnion`).
-/

open MeasureTheory Set Filter Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments.Main

theorem polyI : PolyI := fun f h hf h0 => theorem_poly_i f h hf h0

theorem polyGrowth : PolyGrowth := fun f h => poly_growth f h

/-! ## Semialgebraic pairs -/

theorem thm_1_2 (P : SemialgPair) (h : ∃ m₀, ∀ m ≥ m₀, P.moment m = 0) :
    piP (P.mass {0}ᶜ) ∧ (∀ a ≠ 0, piP (P.mass {a})) ∧ ∀ j ≥ 1, piP (P.moment j) :=
  theorem_mass P h

theorem cor_1_3 (P : SemialgPair) (h0 : P.mass {0}ᶜ ≠ 0) (halg : P.mass {0}ᶜ ∈ KZ.Qbar) :
    ∀ m₀, ∃ m ≥ m₀, P.moment m ≠ 0 :=
  corollary_alg P h0 halg

theorem cor_1_3' {n : ℕ} {A : Set (Fin n → ℝ)} (hA : SemialgSet A)
    (hvol : (volume A).toReal ≠ 0) (hvalg : IsAlgebraic ℚ (volume A).toReal)
    {f : (Fin n → ℝ) → ℂ} (hf : SemialgFun f) {R : ℝ} (hb : ∀ x ∈ A, ‖f x‖ ≤ R)
    (hne : ∀ᵐ x, x ∈ A → f x ≠ 0) : ∀ m₀, ∃ m ≥ m₀, ∫ x in A, f x ^ m ≠ 0 :=
  corollary_alg_set hA hvol hvalg hf hb hne

theorem thm_1_4 (P : SemialgPair) (r : RatFunc ℂ) (h : P.GermIs r) :
    (∀ a, r.denom.eval a = 0 → a ∈ KZ.Qbar) ∧
    ∀ a c, IsPrincipalPart (fun s => r.eval (RingHom.id ℂ) s) a c →
      piP (c 0 - P.mass {a}) ∧ ∀ k ≥ 1, piP (c k) :=
  theorem_rational P r h

theorem prop_1_5 {c : ℂ} (hc : piP c) :
    ∃ P : SemialgPair, (∀ m ≥ 1, P.moment m = 0) ∧ P.mass {0} = 0 ∧ P.moment 0 = c :=
  proposition_sharp hc

theorem prop_1_5' : (Real.pi : ℂ)⁻¹ ∈ KZ.periodRing ↔
    ∃ P : SemialgPair, (∀ m ≥ 1, P.moment m = 0) ∧ P.mass {0}ᶜ = 1 :=
  proposition_sharp_iff

theorem thm_1_8 (P : SemialgPairR) :
    limsupRoot P.moment = 0 ↔ ∃ m₀, ∀ m ≥ m₀, P.moment m = 0 :=
  theorem_growth_real P

theorem thm_1_8_algebraic (P : SemialgPair) : IsAlgebraic ℚ (limsupRoot P.moment) :=
  theorem_growth_algebraic P

/-! ## Polynomials with complex coefficients -/

theorem thm_1_9_iii_cube {n : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f ≠ 0) :
    0 < limsupRoot fun m => ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m :=
  corollary_cubegrowth polyGrowth hf

section

variable {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)

theorem thm_1_9_i (hf : ∀ i, f i ≠ 0) (h0 : ∃ m₀, ∀ m ≥ m₀, polyMoment f h m = 0) :
    ∀ m, polyMoment f h m = 0 :=
  theorem_poly_i f h hf h0

theorem thm_1_9_iii (hf : ∀ i, f i ≠ 0) (hne : ∃ m, polyMoment f h m ≠ 0) :
    0 < limsupRoot (polyMoment f h) :=
  theorem_poly_ii polyGrowth f h hf hne

theorem thm_1_9_ii_recurrence (hf : ∀ i c, f i ≠ MvPolynomial.C c) {d : ℕ} (a : Fin (d + 1) → ℂ)
    (ha : a ≠ 0) (h0 : ∃ m₀, ∀ m ≥ m₀, ∑ j, a j * polyMoment f h (m + j) = 0) :
    ∀ m, polyMoment f h m = 0 :=
  theorem_poly_iii f h hf a ha h0

theorem thm_1_9_ii (hf : ∀ i c, f i ≠ MvPolynomial.C c) (hne : ∃ m, polyMoment f h m ≠ 0) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk (polyMoment f h)) :=
  theorem_alg_ii f h hf hne

end

theorem cor_1_10 {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : f ≠ 0)
    (hv : ∃ m₀, ∀ m ≥ m₀, ∫ x in A, evR f x ^ m * evR h x = 0) :
    ∀ m, ∫ x in A, evR f x ^ m * evR h x = 0 :=
  corollary_polytope polyI hA f h hf hv

theorem thm_1_6 (P : SemialgPair) (hm : ∀ m, P.moment m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)) :
    ∃ (S : Finset ℂ) (c : ℂ → ℂ),
      (∀ a ∈ S, a ∈ KZ.Qbar ∧ c a ∈ KZ.Qbar ∧ piP (c a - P.mass {a})) ∧
      (∃ T : ℝ, ∀ s, T < ‖s‖ →
        HasSum (fun m => P.moment m * s⁻¹ ^ (m + 1)) (∑ a ∈ S, c a / (s - a))) ∧
      ∀ m, P.moment m = ∑ a ∈ S, c a * a ^ m :=
  theorem_alg_i P hm halg

theorem cor_1_7 {a : ℕ → ℂ} (ha : ∀ m, a m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk a)) (P : SemialgPair)
    (hP : ∀ m, P.moment m = a m) :
    ∃ (S : Finset ℂ) (c : ℂ → ℂ), (∀ α ∈ S, α ∈ KZ.Qbar ∧ c α ∈ KZ.Qbar) ∧
      ∀ m, a m = ∑ α ∈ S, c α * α ^ m :=
  corollary_catalan ha halg P hP

section

variable {n k : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A) {h : MvPolynomial (Fin n) ℂ}
  (hh : ∫ x in A, evR h x ≠ 0) (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ))

include hA hh

theorem thm_1_11_i (h0 : ∃ m₀, ∀ m ≥ m₀, matMoment A F h m = 0) : F ^ k = 0 :=
  theorem_matrix_i hA hh F h0

theorem thm_1_11_i' (hF : F ^ k ≠ 0) : 0 < limsupRoot (matMoment A F h) :=
  theorem_matrix_growth hA hh F hF

omit hA hh in
theorem thm_1_11_ii (hF : ∃ χ : Polynomial ℂ, F.charpoly = χ.map MvPolynomial.C) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧ (q : PowerSeries ℂ) * PowerSeries.mk (matMoment A F h) = p :=
  theorem_matrix_ii_const F A h hF

theorem thm_1_11_ii' (hF : ¬ ∃ χ : Polynomial ℂ, F.charpoly = χ.map MvPolynomial.C) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk (matMoment A F h)) :=
  theorem_matrix_ii hA hh F hF

end

/-! ## Factorial moments, Mathieu subspaces -/

theorem thm_1_12 {n d e : ℕ} (f g : MvPolynomial (Fin n) ℂ) (hf : f.IsHomogeneous d)
    (hg : g.IsHomogeneous e) (hf0 : f ≠ 0) :
    ((∃ m₀, ∀ m ≥ m₀, factorialL _ (g * f ^ m) = 0) → ∀ m, factorialL _ (g * f ^ m) = 0) ∧
      {m : ℕ | factorialL _ (f ^ m) ≠ 0}.Infinite :=
  theorem_factorial polyI f g hf hg hf0

theorem thm_1_12_blocks {k : ℕ} {n : Fin k → ℕ} (f g : MvPolynomial (Σ b, Fin (n b)) ℂ)
    {d e : Fin k → ℕ} (hf : IsBlockHomogeneous f d) (hg : IsBlockHomogeneous g e) (hf0 : f ≠ 0) :
    ((∃ m₀, ∀ m ≥ m₀, factorialL _ (g * f ^ m) = 0) → ∀ m, factorialL _ (g * f ^ m) = 0) ∧
      {m : ℕ | factorialL _ (f ^ m) ≠ 0}.Infinite :=
  ⟨theorem_factorial_blocks polyI f g hf hg hf0, theorem_factorial_blocks_infinite polyI f hf hf0⟩

open scoped Nat in
theorem thm_1_13 {a b d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (p : MvPolynomial (Fin a) ℂ)
    (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) (R : MvPolynomial (Option (Fin b)) ℂ)
    (hR : R.totalDegree < d) :
    (limsupRoot (fun m => factorialL _ (inhomPoly p R ^ m) / ((d * m + a - 1)! : ℂ)) =
      limsupRoot fun m => factorialL _ (p ^ m) / ((d * m + a - 1)! : ℂ)) ∧
    0 < limsupRoot (fun m => factorialL _ (p ^ m) / ((d * m + a - 1)! : ℂ)) ∧
    {m : ℕ | factorialL _ (inhomPoly p R ^ m) ≠ 0}.Infinite :=
  theorem_inhom polyGrowth ha hd p hp hp0 R hR

theorem cor_1_14 {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (h : MvPolynomial (Fin n) ℂ) (hh : ∫ x in A, evR h x ≠ 0) :
    (∀ f, (∃ m₀, ∀ m ≥ m₀, f ^ m ∈ momentKernel A hA.isCompact h) → f = 0) ∧
      IsMathieuSubspace (momentKernel A hA.isCompact h) :=
  corollary_zhao polyI hA h hh

/-! ## Further results -/

theorem prop_7_3 (n k b : ℕ) :
    ∃ N, ∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → f.support.card ≤ k →
      ∃ m, b ≤ m ∧ m ≤ N ∧ ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m ≠ 0 :=
  proposition_finite n k b

theorem thm_7_5 (n d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : MvPolynomial (Fin n) ℂ, f.totalDegree ≤ d →
      ∀ x ∈ Icc (0 : Fin n → ℝ) 1,
        c * ‖evR f x‖ ≤ limsupRoot fun m => ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m :=
  theorem_uniform n d

theorem prop_10_1 : ∃ φ ψ : (Fin 3 → ℝ) → ℂ, SemialgFun φ ∧ SemialgFun ψ ∧
    Continuous φ ∧ Continuous ψ ∧
    (∀ᵐ x ∂(volume.restrict (Icc (0 : Fin 3 → ℝ) 1)), φ x - (96 / Real.pi : ℂ) * ψ x ≠ 0) ∧
    ∀ m : ℕ, 1 ≤ m → ∫ x in Icc (0 : Fin 3 → ℝ) 1, (φ x - (96 / Real.pi : ℂ) * ψ x) ^ m = 0 :=
  proposition_transc

theorem thm_10_4_compact {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAlgPolytopeUnion A)
    (h : MvPolynomial (Fin n) ℂ) (hh : ∀ s, h.coeff s ∈ KZ.Qbar) (h0 : ∫ x in A, evR h x ≠ 0)
    (ν : Measure (Fin n → ℝ)) (hν : ∃ K, IsCompact K ∧ ν Kᶜ = 0)
    (g : (Fin n → ℝ) → ℂ) (hg : Integrable g ν)
    (hmom : ∀ β : Fin n →₀ ℕ, ∃ q : Polynomial KZ.Qbar,
      ∫ x, (∏ i, (x i : ℂ) ^ β i) * g x ∂ν = (Real.pi : ℂ) * Polynomial.aeval (Real.pi : ℂ) q)
    (f : MvPolynomial (Fin n) ℂ)
    (hv : ∃ m₀, ∀ m ≥ m₀, (∫ x in A, evR f x ^ m * evR h x) + ∫ x, evR f x ^ m * g x ∂ν = 0) :
    f = 0 :=
  theorem_disc hA h hh h0 ν hν g hg hmom f hv

end SemialgMoments.Main

end
