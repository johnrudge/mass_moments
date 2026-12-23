module

public import SemialgMoments.Main
public import SemialgMoments.New.Conseq1
public import SemialgMoments.New.MassCatalan
public import SemialgMoments.New.MassLower
public import SemialgMoments.New.MassFinite
public import SemialgMoments.New.MassPoly

/-!
# Statements of the paper which are not in `Main.lean`

The numbering is that of paper. Definitions needed to read the statements, besides those listed
in `Main.lean`:
`MassCatalan` (`SemialgOnCube`, `cubeLaw`, `mpMeasure`), `New.SemicircleMeasure` (`scMeasure`),
`New.ArcsineMeasure` (`asMeasure`), `MassLower` (`conjNorm`, `conjSumNorm`, `lcmPow`), `Inhom` (`l1`),
`MassFinite` (`Determines`, `leastN`).
-/

open MeasureTheory Set Filter Topology Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments.MassExtra

/-! ## Corollary 1.7 -/

/-- Corollary 1.7 (i). -/
theorem cor_1_7_i {a : ℕ → ℂ} (ha : ∀ m, a m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk a)) :
    (∃ P : SemialgPair, ∀ m, P.moment m = a m) ↔
      ∃ (S : Finset ℂ) (c : ℂ → ℂ), (∀ α ∈ S, α ∈ KZ.Qbar ∧ c α ∈ KZ.Qbar) ∧
        ∀ m, a m = ∑ α ∈ S, c α * α ^ m :=
  prop1 ha halg

/-- Corollary 1.7 (i), the Catalan numbers. -/
theorem cor_1_7_i_catalan : ¬ ∃ P : SemialgPair, ∀ m, P.moment m = (catalan m : ℂ) :=
  catalan_not_moment

/-- Corollary 1.7 (i), the central binomial coefficients. -/
theorem cor_1_7_i_centralBinom :
    ¬ ∃ P : SemialgPair, ∀ m, P.moment m = (Nat.centralBinom m : ℂ) :=
  centralBinom_not_moment

/-- Corollary 1.7 (ii). -/
theorem cor_1_7_ii {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ)
    (hint : ∀ m : ℕ, IntegrableOn (fun x => φ x ^ m) (Icc 0 1))
    (hQ : ∀ m : ℕ, IsAlgebraic ℚ (∫ x in Icc (0 : Fin N → ℝ) 1, φ x ^ m))
    (halg : IsAlgebraic (Polynomial ℂ)
      (PowerSeries.mk fun m => ((∫ x in Icc (0 : Fin N → ℝ) 1, φ x ^ m : ℝ) : ℂ))) :
    ∃ S : Finset ℝ, ∀ᵐ x ∂volume.restrict (Icc (0 : Fin N → ℝ) 1), φ x ∈ S :=
  cube_finite_values hφ hint hQ halg

/-- The text after Corollary 1.7: the semicircle law on `[-2,2]`. -/
theorem not_semicircle {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ) :
    Measure.map φ (volume.restrict (Icc (0 : Fin N → ℝ) 1)) ≠ scMeasure :=
  cubeLaw_ne_semicircle hφ

/-- The text after Corollary 1.7: the arcsine law on `[-2,2]`. -/
theorem not_arcsine {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ) :
    Measure.map φ (volume.restrict (Icc (0 : Fin N → ℝ) 1)) ≠ asMeasure :=
  cubeLaw_ne_arcsine hφ

/-- The semicircle laws with algebraic centre `b` and radius `2|a|`. -/
theorem not_semicircle_affine {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ) {a b : ℝ}
    (ha0 : a ≠ 0) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    Measure.map φ (volume.restrict (Icc (0 : Fin N → ℝ) 1)) ≠
      Measure.map (fun y => a * y + b) scMeasure :=
  cubeLaw_ne_affine scMeasure_supp scMeasure_not_moment hφ ha0 ha hb

/-- The arcsine laws on intervals with algebraic end points `b ± 2a`. -/
theorem not_arcsine_affine {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ) {a b : ℝ}
    (ha0 : a ≠ 0) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    Measure.map φ (volume.restrict (Icc (0 : Fin N → ℝ) 1)) ≠
      Measure.map (fun y => a * y + b) asMeasure :=
  cubeLaw_ne_affine asMeasure_supp asMeasure_not_moment hφ ha0 ha hb

/-- The text after Corollary 1.7: the Marchenko–Pastur laws with algebraic parameter. -/
theorem not_marchenkoPastur {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ) {c : ℝ}
    (hc : 0 < c) (hcQ : IsAlgebraic ℚ c) :
    Measure.map φ (volume.restrict (Icc (0 : Fin N → ℝ) 1)) ≠ mpMeasure c :=
  cubeLaw_ne_mp hφ hc hcQ

/-! ## Theorem 1.9 (iii) -/

theorem thm_1_9_iii {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i, f i ≠ 0) (hne : ∃ m, polyMoment f h m ≠ 0) :
    0 < limsupRoot (polyMoment f h) ∧
      ((∀ i s, AddMonoidAlgebra.coeff (f i) s ∈ KZ.Qbar) →
        (∀ i s, AddMonoidAlgebra.coeff (h i) s ∈ KZ.Qbar) →
        IsAlgebraic ℚ (limsupRoot (polyMoment f h))) :=
  ⟨Main.thm_1_9_iii f h hf hne, poly_limsup_algebraic f h⟩

/-! ## Corollary 1.10 and the remark after its proof -/

theorem cor_1_10 {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : f ≠ 0) :
    ((∃ m₀, ∀ m ≥ m₀, ∫ x in A, evR f x ^ m * evR h x = 0) →
      (∀ m : ℕ, ∫ x in A, evR f x ^ m * evR h x = 0) ∧ ∫ x in A, evR h x = 0) ∧
    ((∀ c, f ≠ MvPolynomial.C c) → ∫ x in A, evR h x ≠ 0 →
      ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => ∫ x in A, evR f x ^ m * evR h x)) :=
  ⟨fun hv => by
    have h1 := Main.cor_1_10 hA f h hf hv
    exact ⟨h1, by simpa using h1 0⟩,
  fun hc h0 => alg_ii_polytope hA f h hc ⟨0, by simpa using h0⟩⟩

theorem remark_1_10 {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : f ≠ 0) (hh : ∫ x in A, evR h x ≠ 0) :
    0 < limsupRoot fun m => ∫ x in A, evR f x ^ m * evR h x :=
  polytope_limsup_pos hA f h hf ⟨0, by simpa using hh⟩

theorem remark_1_10_algebraic {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAlgPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : ∀ s, AddMonoidAlgebra.coeff f s ∈ KZ.Qbar)
    (hh : ∀ s, AddMonoidAlgebra.coeff h s ∈ KZ.Qbar) :
    IsAlgebraic ℚ (limsupRoot fun m => ∫ x in A, evR f x ^ m * evR h x) :=
  polytope_limsup_algebraic hA f h hf hh

/-! ## Theorem 1.13 -/

open scoped Nat in
/-- Theorem 1.13, all statements, and the algebraicity of the upper limit when the coefficients of `p`
are algebraic (which is not stated in the manuscript). -/
theorem thm_1_13 {a b d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (p : MvPolynomial (Fin a) ℂ)
    (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) (R : MvPolynomial (Option (Fin b)) ℂ)
    (hR : R.totalDegree < d) :
    {m : ℕ | factorialL _ (inhomPoly p R ^ m) ≠ 0}.Infinite ∧
    (limsupRoot (fun m => factorialL _ (inhomPoly p R ^ m) / ((d * m + a - 1)! : ℂ)) =
      limsupRoot fun m => factorialL _ (p ^ m) / ((d * m + a - 1)! : ℂ)) ∧
    0 < limsupRoot (fun m => factorialL _ (inhomPoly p R ^ m) / ((d * m + a - 1)! : ℂ)) ∧
    ((∀ s, AddMonoidAlgebra.coeff p s ∈ KZ.Qbar) →
      IsAlgebraic ℚ (limsupRoot fun m =>
        factorialL _ (inhomPoly p R ^ m) / ((d * m + a - 1)! : ℂ))) := by
  obtain ⟨h1, h2, h3⟩ := Main.thm_1_13 ha hd p hp hp0 R hR
  exact ⟨h3, h1, h1 ▸ h2, fun hQ => inhom_limsup_algebraic ha hd p hp hp0 hQ R hR⟩

open scoped Nat in
/-- The end of the proof of Theorem 1.13 (`a = 1`): for `f = c x^d + R(x,y)`, `deg R < d`, and `r` the
coefficient of `x^{d-1}` in `R`, `L(f^m)/(c^m (dm)!) → e^{r/(dc)}`; so `L(f^m) ≠ 0` for all large `m`. -/
theorem thm_1_13_one {b d : ℕ} (hd : 1 ≤ d) {c : ℂ} (hc : c ≠ 0)
    (R : MvPolynomial (Option (Fin b)) ℂ) (hR : R.totalDegree < d) :
    Tendsto (fun m : ℕ => factorialL _ (inhomPoly (MvPolynomial.C c * MvPolynomial.X (0 : Fin 1) ^ d)
      R ^ m) / (c ^ m * ((d * m)! : ℂ))) atTop
      (𝓝 (Complex.exp (AddMonoidAlgebra.coeff R (Finsupp.single none (d - 1)) / (d * c)))) ∧
    ∀ᶠ m : ℕ in atTop, factorialL _ (inhomPoly (MvPolynomial.C c * MvPolynomial.X (0 : Fin 1) ^ d)
      R ^ m) ≠ 0 :=
  ⟨tendsto_factorial_one hd hc R hR, eventually_factorial_one_ne_zero hd hc R hR⟩

/-! ## Theorem 7.2 -/

section Lower

variable {K : Type*} [Field K] [NumberField K] (σ₀ : K →+* ℂ) {r : ℕ} {n : Fin r → ℕ}
  (f h : ∀ i, MvPolynomial (Fin (n i)) K) {d d' A B : ℕ}

/-- Theorem 7.2, first part. `K` is a number field with an embedding `σ₀` in `ℂ`, `D = [K:ℚ]`,
`n = max n_i`, `q_m = lcm(1,…,md+d'+1)^n`, `‖f‖ = max_{σ,i} |σ f_i|₁`, `‖h‖ = max_σ Σ_i |σ h_i|₁`. -/
theorem thm_7_2 (hd : ∀ i j, (f i).degreeOf j ≤ d) (hd' : ∀ i j, (h i).degreeOf j ≤ d')
    (hA : ∀ i s, IsIntegral ℤ ((A : K) * AddMonoidAlgebra.coeff (f i) s))
    (hB : ∀ i s, IsIntegral ℤ ((B : K) * AddMonoidAlgebra.coeff (h i) s)) (m : ℕ) :
    polyMoment (fun i => MvPolynomial.map σ₀ (f i)) (fun i => MvPolynomial.map σ₀ (h i)) m = 0 ∨
    (((A : ℝ) ^ m * B * lcmPow (Finset.univ.sup n) d d' m) ^ Module.finrank ℚ K)⁻¹ *
        ((conjNorm f ^ m * conjSumNorm h) ^ (Module.finrank ℚ K - 1))⁻¹ ≤
      ‖polyMoment (fun i => MvPolynomial.map σ₀ (f i)) (fun i => MvPolynomial.map σ₀ (h i)) m‖ :=
  lower_bound σ₀ f h (fun i => Finset.le_sup (Finset.mem_univ i)) hd hd' hA hB m

/-- Theorem 7.2, second part, with `4` in place of `e` (unconditional). -/
theorem thm_7_2_limsup_four (hB1 : 1 ≤ B)
    (hd : ∀ i j, (f i).degreeOf j ≤ d) (hd' : ∀ i j, (h i).degreeOf j ≤ d')
    (hA : ∀ i s, IsIntegral ℤ ((A : K) * AddMonoidAlgebra.coeff (f i) s))
    (hB : ∀ i s, IsIntegral ℤ ((B : K) * AddMonoidAlgebra.coeff (h i) s)) (hf : ∀ i, f i ≠ 0)
    (hne : ∃ m, polyMoment (fun i => MvPolynomial.map σ₀ (f i))
      (fun i => MvPolynomial.map σ₀ (h i)) m ≠ 0) :
    ((A : ℝ) ^ Module.finrank ℚ K)⁻¹ * ((4 : ℝ) ^ (Finset.univ.sup n * d * Module.finrank ℚ K))⁻¹ *
        (conjNorm f ^ (Module.finrank ℚ K - 1))⁻¹ ≤
      limsupRoot (polyMoment (fun i => MvPolynomial.map σ₀ (f i))
        (fun i => MvPolynomial.map σ₀ (h i))) := by
  have h1 := lower_limsup lcmRate_log_four σ₀ f h hB1
    (fun i => Finset.le_sup (f := n) (Finset.mem_univ i)) hd hd' hA hB hf hne
  have h2 : Real.exp (-(Real.log 4 * (Finset.univ.sup n : ℕ) * d * Module.finrank ℚ K)) =
      ((4 : ℝ) ^ (Finset.univ.sup n * d * Module.finrank ℚ K))⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_log (show (0 : ℝ) < 4 by norm_num), ← Real.exp_nat_mul,
      Real.exp_log (show (0 : ℝ) < 4 by norm_num)]
    congr 2; push_cast; ring
  rwa [h2] at h1

/-- Theorem 7.2, second part, with the constant `e`. The prime number theorem, which is not in
Mathlib, is the **hypothesis** `hPNT`, in the form `log lcm(1,…,N) / N → 1`. -/
theorem thm_7_2_limsup_exp (hPNT : Tendsto (fun N : ℕ =>
      Real.log ((Finset.Icc 1 N).lcm id : ℕ) / N) atTop (𝓝 1)) (hB1 : 1 ≤ B)
    (hd : ∀ i j, (f i).degreeOf j ≤ d) (hd' : ∀ i j, (h i).degreeOf j ≤ d')
    (hA : ∀ i s, IsIntegral ℤ ((A : K) * AddMonoidAlgebra.coeff (f i) s))
    (hB : ∀ i s, IsIntegral ℤ ((B : K) * AddMonoidAlgebra.coeff (h i) s)) (hf : ∀ i, f i ≠ 0)
    (hne : ∃ m, polyMoment (fun i => MvPolynomial.map σ₀ (f i))
      (fun i => MvPolynomial.map σ₀ (h i)) m ≠ 0) :
    ((A : ℝ) ^ Module.finrank ℚ K)⁻¹ *
        Real.exp (-((Finset.univ.sup n * d * Module.finrank ℚ K : ℕ) : ℝ)) *
        (conjNorm f ^ (Module.finrank ℚ K - 1))⁻¹ ≤
      limsupRoot (polyMoment (fun i => MvPolynomial.map σ₀ (f i))
        (fun i => MvPolynomial.map σ₀ (h i))) := by
  have h1 := lower_limsup (lcmRate_one hPNT) σ₀ f h hB1
    (fun i => Finset.le_sup (f := n) (Finset.mem_univ i)) hd hd' hA hB hf hne
  simpa only [one_mul, Nat.cast_mul] using h1

end Lower

/-- The form of Theorem 7.2 which is quoted in the introduction: for algebraic coefficients there is a
`C` with `M_m = 0` or `|M_m| ≥ C^{-m-1}` for every `m`. -/
theorem thm_7_2_const {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i s, AddMonoidAlgebra.coeff (f i) s ∈ KZ.Qbar)
    (hh : ∀ i s, AddMonoidAlgebra.coeff (h i) s ∈ KZ.Qbar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m, polyMoment f h m = 0 ∨ (C ^ (m + 1))⁻¹ ≤ ‖polyMoment f h m‖ :=
  exists_lower_const_qbar f h hf hh

/-! ## Theorem 7.4 -/

theorem thm_7_4 (n d d' r : ℕ) :
    ∃ N, ∀ (k : ℕ) (V : Fin k → Fin (n + 1) → (Fin n → ℝ)), k ≤ r →
      (∀ i, AffineIndependent ℝ (V i)) →
      Pairwise (Function.onFun Disjoint fun i => interior (convexHull ℝ (range (V i)))) →
      ∀ h f : MvPolynomial (Fin n) ℂ, h.totalDegree ≤ d' →
        ∫ x in ⋃ i, convexHull ℝ (range (V i)), evR h x ≠ 0 →
        f ≠ 0 → f.totalDegree ≤ d →
        ∃ m, 1 ≤ m ∧ m ≤ N ∧
          ∫ x in ⋃ i, convexHull ℝ (range (V i)), evR f x ^ m * evR h x ≠ 0 :=
  polyfinite n d d' r

/-- The text after Theorem 7.4: the least `N` for the cube, `h = 1` and degree at most `d` exists and
is at least `(n+d choose n)`. -/
theorem remark_7_4 (n d : ℕ) :
    Determines n d (leastN n d) ∧ (∀ N, Determines n d N → leastN n d ≤ N) ∧
      (n + d).choose n ≤ leastN n d :=
  ⟨determines_leastN n d, fun _ h => Nat.sInf_le h, choose_le_leastN n d⟩

end SemialgMoments.MassExtra

end
