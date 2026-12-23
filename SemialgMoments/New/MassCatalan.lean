module

public import SemialgMoments.New.Conseq3
public import SemialgMoments.New.SemicircleMeasure
public import SemialgMoments.New.ArcsineMeasure

/-!
# Exact simulation (paper, Corollary 1.7 (ii))

* `SemialgOnCube φ`: the graph of `φ` over `[0,1]^N` is semialgebraic over the real algebraic numbers.
* `cubeLaw φ`: the law of `φ(U)`, `U` uniform on `[0,1]^N`.
* `cube_finite_values`: if all moments of `φ(U)` are finite and algebraic and the generating function
  is algebraic over `ℂ(t)`, then `φ(U)` takes finitely many values up to a null set.
* `cubeLaw_ne_semicircle`, `cubeLaw_ne_arcsine`, `cubeLaw_ne_mp`: the semicircle and arcsine laws and
  the Marchenko–Pastur laws with algebraic parameter are not of the form `cubeLaw φ`.
-/

open MeasureTheory Set Filter Problem26
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Semialgebraic functions on the cube -/

/-- `φ` is semialgebraic on `[0,1]^N`: the set `{(x, φ x) : x ∈ [0,1]^N} ⊆ ℝ^{N+1}` is semialgebraic
over the real algebraic numbers. Nothing is assumed about `φ` outside the cube. -/
def SemialgOnCube {N : ℕ} (φ : (Fin N → ℝ) → ℝ) : Prop :=
  SemialgSet {y : Fin (N + 1) → ℝ | (fun i => y (Fin.castSucc i)) ∈ Icc (0 : Fin N → ℝ) 1 ∧
    y (Fin.last N) = φ fun i => y (Fin.castSucc i)}

/-- The law of `φ(U)` with `U` uniformly distributed on `[0,1]^N`. -/
def cubeLaw {N : ℕ} (φ : (Fin N → ℝ) → ℝ) : Measure ℝ :=
  Measure.map φ (volume.restrict (Icc (0 : Fin N → ℝ) 1))

theorem sa_mem_cube {N : ℕ} : Geo.SA ∅ (fun x : Fin N → ℝ => x ∈ Icc (0 : Fin N → ℝ) 1) := by
  have : (fun x : Fin N → ℝ => x ∈ Icc (0 : Fin N → ℝ) 1) = fun x => ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
    ext x; simp only [mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply, Pi.one_apply]
  rw [this]; sadef

theorem SemialgOnCube.sa_indicator {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (h : SemialgOnCube φ) :
    Geo.SA ∅ ((Icc (0 : Fin N → ℝ) 1).indicator φ) := by
  classical
  have h1 := semialgSet_iff.1 h
  rw [Geo.SA.graph_iff]
  let T : (Fin N → ℝ) × ℝ → (Fin (N + 1) → ℝ) := fun p => Fin.snoc p.1 p.2
  have hT : Geo.SA ∅ T := by
    refine Geo.SA.pi fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [T, Fin.snoc_last]; sadef
    · simp only [T, Fin.snoc_castSucc]; sadef
  have h2 := h1.comp hT
  have h3 : Geo.SA ∅ (fun p : (Fin N → ℝ) × ℝ => p.1 ∈ Icc (0 : Fin N → ℝ) 1) :=
    sa_mem_cube.comp (by sadef)
  have h4 : Geo.SA ∅ (fun p : (Fin N → ℝ) × ℝ =>
      (T p ∈ {y : Fin (N + 1) → ℝ | (fun i => y (Fin.castSucc i)) ∈ Icc (0 : Fin N → ℝ) 1 ∧
        y (Fin.last N) = φ fun i => y (Fin.castSucc i)}) ∨
      (¬ (p.1 ∈ Icc (0 : Fin N → ℝ) 1) ∧ p.2 = 0)) := by sadef
  refine h4.congr fun p => ?_
  simp only [T, mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last]
  by_cases hp : p.1 ∈ Icc (0 : Fin N → ℝ) 1
  · simp [hp, eq_comm]
  · simp [hp, eq_comm]

section

variable {N : ℕ} {φ : (Fin N → ℝ) → ℝ}

theorem SemialgOnCube.aemeasurable (h : SemialgOnCube φ) :
    AEMeasurable φ (volume.restrict (Icc (0 : Fin N → ℝ) 1)) := by
  have h1 : Geo.SA ∅ (fun x => (((Icc (0 : Fin N → ℝ) 1).indicator φ x : ℝ) : ℂ)) := by
    have := h.sa_indicator
    sadef
  have h2 : Measurable ((Icc (0 : Fin N → ℝ) 1).indicator φ) :=
    Complex.measurable_re.comp (measurable_of_sa h1)
  refine ⟨_, h2, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [indicator_of_mem hx]

instance (φ : (Fin N → ℝ) → ℝ) : IsFiniteMeasure (cubeLaw φ) := by
  unfold cubeLaw
  have : IsFiniteMeasure (volume.restrict (Icc (0 : Fin N → ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  infer_instance

instance (φ : (Fin N → ℝ) → ℝ) : IsProbabilityMeasure (cubeLaw φ) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : Fin N → ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]; simp⟩
  unfold cubeLaw
  infer_instance

theorem SemialgOnCube.integrable_iff (h : SemialgOnCube φ) (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) (cubeLaw φ) ↔ IntegrableOn (fun x => φ x ^ m) (Icc 0 1) :=
  integrable_map_measure (by fun_prop) h.aemeasurable

theorem SemialgOnCube.integral (h : SemialgOnCube φ) (m : ℕ) :
    ∫ x, x ^ m ∂cubeLaw φ = ∫ x in Icc (0 : Fin N → ℝ) 1, φ x ^ m :=
  integral_map h.aemeasurable (by fun_prop)

/-- **The pair of a semialgebraic random variable.** For `a, b, c` real algebraic, the numbers
`c ∫ (a φ + b)^m φ^k` over the cube are the moments of a semialgebraic pair, if they converge. -/
theorem SemialgOnCube.exists_pair (h : SemialgOnCube φ)
    (hint : ∀ m : ℕ, IntegrableOn (fun x => φ x ^ m) (Icc 0 1)) {a b : ℝ}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (k : ℕ) :
    ∃ P : SemialgPair, ∀ m, P.moment m =
      ((∫ x in Icc (0 : Fin N → ℝ) 1, (a * φ x + b) ^ m * φ x ^ k : ℝ) : ℂ) := by
  classical
  let ψ := (Icc (0 : Fin N → ℝ) 1).indicator φ
  have hψ : Geo.SA ∅ ψ := h.sa_indicator
  have hac : Geo.SA.Const ∅ a := Geo.SA.real_alg ha
  have hbc : Geo.SA.Const ∅ b := Geo.SA.real_alg hb
  have hg : (fun x : Fin N → ℝ => (Icc (0 : Fin N → ℝ) 1).indicator (fun y => ((φ y ^ k : ℝ) : ℂ)) x)
      = fun x => if x ∈ Icc (0 : Fin N → ℝ) 1 then ((ψ x ^ k : ℝ) : ℂ) else 0 := by
    ext x; by_cases hx : x ∈ Icc (0 : Fin N → ℝ) 1 <;> simp [ψ, hx]
  have hprod : ∀ m : ℕ, (fun x => ((a * ψ x + b : ℝ) : ℂ) ^ m *
      (Icc (0 : Fin N → ℝ) 1).indicator (fun y => ((φ y ^ k : ℝ) : ℂ)) x) =
      (Icc (0 : Fin N → ℝ) 1).indicator fun x => (((a * φ x + b) ^ m * φ x ^ k : ℝ) : ℂ) := by
    intro m; ext x; by_cases hx : x ∈ Icc (0 : Fin N → ℝ) 1 <;> simp [ψ, hx]
  have hi : ∀ m : ℕ, IntegrableOn (fun x => (a * φ x + b) ^ m * φ x ^ k) (Icc 0 1) := by
    intro m
    have : (fun x => (a * φ x + b) ^ m * φ x ^ k) = fun x =>
        ∑ j ∈ Finset.range (m + 1), (a ^ j * b ^ (m - j) * (m.choose j)) * φ x ^ (j + k) := by
      ext x
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, pow_add]; ring
    rw [this]
    exact integrable_finsetSum _ fun j _ => (hint (j + k)).const_mul _
  refine ⟨{ r := 1
            N := fun _ => N
            f := fun _ x => ((a * ψ x + b : ℝ) : ℂ)
            g := fun _ => (Icc (0 : Fin N → ℝ) 1).indicator fun y => ((φ y ^ k : ℝ) : ℂ)
            semialg_f := fun _ => semialgFun_iff.2 (by sadef)
            semialg_g := fun _ => semialgFun_iff.2 (by
              have h1 : Geo.SA ∅ (fun x : Fin N → ℝ => x ∈ Icc (0 : Fin N → ℝ) 1) := sa_mem_cube
              exact (show Geo.SA ∅ (fun x : Fin N → ℝ => (Icc (0 : Fin N → ℝ) 1).indicator
                (fun y => ((φ y ^ k : ℝ) : ℂ)) x) by rw [hg]; sadef))
            integrable := fun _ m => by
              rw [hprod, integrable_indicator_iff measurableSet_Icc]
              exact (hi m).ofReal }, fun m => ?_⟩
  simp only [SemialgPair.moment, Finset.univ_unique, Finset.sum_singleton]
  rw [hprod, integral_indicator measurableSet_Icc]
  exact integral_ofReal

end

/-! ## Finitely atomic measures, without a bound for the support -/

/-- If all the moments of `ν` exist and are a finite exponential sum, then `ν` is finitely atomic. -/
theorem finite_atoms_of_finsum' {ν : Measure ℝ} (hint : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) ν)
    {S : Finset ℂ} {c : ℂ → ℂ} (h : ∀ m : ℕ, ((∫ x, x ^ m ∂ν : ℝ) : ℂ) = ∑ α ∈ S, c α * α ^ m) :
    ν (↑(S.image Complex.re))ᶜ = 0 := by
  classical
  have hintC : ∀ p : Polynomial ℂ, Integrable (fun x : ℝ => p.eval (x : ℂ)) ν := by
    intro p
    have : (fun x : ℝ => p.eval (x : ℂ)) =
        fun x : ℝ => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ((x ^ i : ℝ) : ℂ) := by
      ext x; rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
    rw [this]
    exact integrable_finsetSum _ fun i _ => ((hint i).ofReal).const_mul _
  have hval : ∀ p : Polynomial ℂ, ∫ x, p.eval (x : ℂ) ∂ν = ∑ α ∈ S, c α * p.eval α := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib]
      rw [integral_add (hintC p) (hintC q), hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      rw [integral_const_mul, complex_moment, h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
  set Pr : Polynomial ℂ := ∏ α ∈ S, (Polynomial.X - Polynomial.C α)
  set q : Polynomial ℂ := Pr * Pr.map (starRingEnd ℂ)
  have h1 : ∫ x, q.eval (x : ℂ) ∂ν = 0 := by
    rw [hval]
    refine Finset.sum_eq_zero fun α hα => ?_
    have : Pr.eval α = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hα (by simp)
    simp [q, this]
  have h2 : ∀ x : ℝ, q.eval (x : ℂ) = ((Complex.normSq (Pr.eval (x : ℂ)) : ℝ) : ℂ) := fun x => by
    rw [Polynomial.eval_mul, Polynomial.eval_map, ← Complex.conj_ofReal x,
      Polynomial.eval₂_at_apply, Complex.conj_ofReal, Complex.mul_conj]
  have hi := hintC q
  simp_rw [h2] at h1 hi
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h1
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x => Complex.normSq_nonneg _) hi.re).1 h1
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

/-! ## Corollary 1.7 (ii) -/

/-- **paper, Corollary 1.7 (ii).** Let `φ` be semialgebraic on `[0,1]^N`. If all moments of
`X = φ(U)` are finite and algebraic and `Σ_m E(X^m) t^m` is algebraic over `ℂ(t)`, then `X` takes
only finitely many values, up to a null set. -/
theorem cube_finite_values {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ)
    (hint : ∀ m : ℕ, IntegrableOn (fun x => φ x ^ m) (Icc 0 1))
    (hQ : ∀ m : ℕ, IsAlgebraic ℚ (∫ x in Icc (0 : Fin N → ℝ) 1, φ x ^ m))
    (halg : IsAlgebraic (Polynomial ℂ)
      (PowerSeries.mk fun m => ((∫ x in Icc (0 : Fin N → ℝ) 1, φ x ^ m : ℝ) : ℂ))) :
    ∃ S : Finset ℝ, ∀ᵐ x ∂volume.restrict (Icc (0 : Fin N → ℝ) 1), φ x ∈ S := by
  classical
  obtain ⟨P, hP⟩ := hφ.exists_pair hint isAlgebraic_one isAlgebraic_zero 0
  simp only [one_mul, add_zero, pow_zero, mul_one] at hP
  obtain ⟨S, c, -, h⟩ := corollary_catalan
    (fun m => mem_algebraicClosure_iff.2 ((hQ m).algebraMap (A := ℂ))) halg P hP
  refine ⟨S.image Complex.re, ?_⟩
  have h1 := finite_atoms_of_finsum' (ν := cubeLaw φ) (fun m => (hφ.integrable_iff m).2 (hint m))
    (S := S) (c := c) fun m => by rw [hφ.integral]; exact h m
  rw [cubeLaw, Measure.map_apply_of_aemeasurable hφ.aemeasurable
    (Finset.measurableSet _).compl] at h1
  exact h1

/-! ## The classical laws -/

/-- The moments of a measure which is the law of a semialgebraic function of finitely many uniform
variables are the moments of a semialgebraic pair. -/
theorem exists_pair_of_cubeLaw {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ) {ν : Measure ℝ}
    (hν : cubeLaw φ = ν) (hint : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) ν) {a b : ℝ}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (k : ℕ) :
    ∃ P : SemialgPair, ∀ m, P.moment m = ((∫ x, (a * x + b) ^ m * x ^ k ∂ν : ℝ) : ℂ) := by
  subst hν
  obtain ⟨P, hP⟩ := hφ.exists_pair (fun m => (hφ.integrable_iff m).1 (hint m)) ha hb k
  refine ⟨P, fun m => ?_⟩
  rw [hP, cubeLaw, integral_map hφ.aemeasurable (by fun_prop)]

theorem integrable_pow_of_supp {ν : Measure ℝ} [IsFiniteMeasure ν] {R : ℝ}
    (hsupp : ν (Icc (-R) R)ᶜ = 0) (m : ℕ) : Integrable (fun x : ℝ => x ^ m) ν := by
  have h := integrable_of_supp hsupp (g := fun x : ℝ => ((x ^ m : ℝ) : ℂ)) (by fun_prop)
  exact h.re

/-- **No semialgebraic function of finitely many uniform variables has the semicircle law.** -/
theorem cubeLaw_ne_semicircle {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ) :
    cubeLaw φ ≠ scMeasure := fun h => by
  obtain ⟨P, hP⟩ := exists_pair_of_cubeLaw hφ h (integrable_pow_of_supp scMeasure_supp)
    isAlgebraic_one isAlgebraic_zero 0
  exact scMeasure_not_moment ⟨P, by simpa using hP⟩

/-- **No semialgebraic function of finitely many uniform variables has the arcsine law.** -/
theorem cubeLaw_ne_arcsine {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ) :
    cubeLaw φ ≠ asMeasure := fun h => by
  obtain ⟨P, hP⟩ := exists_pair_of_cubeLaw hφ h (integrable_pow_of_supp asMeasure_supp)
    isAlgebraic_one isAlgebraic_zero 0
  exact asMeasure_not_moment ⟨P, by simpa using hP⟩

/-- If the moments of a compactly supported measure `ν` are not those of a semialgebraic pair, then no
image of `ν` under an affine map `y ↦ a y + b` with algebraic `a ≠ 0`, `b` is of the form `cubeLaw φ`. -/
theorem cubeLaw_ne_affine {ν : Measure ℝ} [IsFiniteMeasure ν] {R : ℝ}
    (hsupp : ν (Icc (-R) R)ᶜ = 0)
    (hν : ¬ ∃ P : SemialgPair, ∀ m, P.moment m = ((∫ x, x ^ m ∂ν : ℝ) : ℂ))
    {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ) {a b : ℝ} (ha0 : a ≠ 0)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    cubeLaw φ ≠ Measure.map (fun y => a * y + b) ν := fun h => by
  have hT : Measurable fun y : ℝ => a * y + b := by fun_prop
  obtain ⟨P, hP⟩ := exists_pair_of_cubeLaw hφ h (fun m => by
    rw [integrable_map_measure (by fun_prop) hT.aemeasurable]
    exact (integrable_of_supp hsupp (g := fun y : ℝ => (((a * y + b) ^ m : ℝ) : ℂ))
      (by fun_prop)).re) (a := a⁻¹) (b := -(b * a⁻¹)) ha.inv (hb.mul ha.inv).neg 0
  refine hν ⟨P, fun m => ?_⟩
  rw [hP, integral_map hT.aemeasurable (by fun_prop)]
  congr 2
  funext y
  have : a⁻¹ * (a * y + b) + -(b * a⁻¹) = y := by field_simp; ring
  rw [this, pow_zero, mul_one]

/-- The Marchenko–Pastur law with parameter `c > 0` (ratio `c`, variance `1`): the density
`√((b-x)(x-a))/(2πcx)` on `[a,b]`, `a = (1-√c)²`, `b = (1+√c)²`, and an atom of mass
`max (1-1/c) 0` at `0`. -/
def mpMeasure (c : ℝ) : Measure ℝ :=
  (volume.restrict (Icc ((1 - √c) ^ 2) ((1 + √c) ^ 2))).withDensity (fun x =>
      ENNReal.ofReal (√(((1 + √c) ^ 2 - x) * (x - (1 - √c) ^ 2)) / (2 * Real.pi * c * x))) +
    ENNReal.ofReal (1 - 1 / c) • Measure.dirac 0

theorem mpMeasure_supp (c : ℝ) :
    mpMeasure c (Icc (-((1 + √c) ^ 2)) ((1 + √c) ^ 2))ᶜ = 0 := by
  have h0 : -((1 + √c) ^ 2) ≤ (1 - √c) ^ 2 := by nlinarith [sq_nonneg (1 + √c), sq_nonneg (1 - √c)]
  rw [mpMeasure, Measure.add_apply, Measure.smul_apply,
    withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl,
    Measure.dirac_apply' _ measurableSet_Icc.compl]
  have h1 : (Icc (-((1 + √c) ^ 2)) ((1 + √c) ^ 2))ᶜ ∩ Icc ((1 - √c) ^ 2) ((1 + √c) ^ 2) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false]
    refine iff_of_false ?_ not_false
    rintro ⟨h2, h3, h4⟩; exact h2 ⟨h0.trans h3, h4⟩
  have h2 : (0 : ℝ) ∈ Icc (-((1 + √c) ^ 2)) ((1 + √c) ^ 2) :=
    ⟨by nlinarith [sq_nonneg (1 + √c)], sq_nonneg _⟩
  simp [h1, h2]

/-- `x dMP(x)` is the image of the semicircle law under `y ↦ √c y + 1 + c`. -/
theorem integral_mpMeasure {c : ℝ} (hc : 0 < c) (m : ℕ) [IsFiniteMeasure (mpMeasure c)] :
    ∫ x, ((√c)⁻¹ * x + -((1 + c) / √c)) ^ m * x ^ 1 ∂mpMeasure c = ∫ y, y ^ m ∂scMeasure := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hs2 : √c ^ 2 = c := Real.sq_sqrt hc.le
  set a := (1 - √c) ^ 2 with ha
  set b := (1 + √c) ^ 2 with hb
  have hab : a ≤ b := by rw [ha, hb]; nlinarith
  have hi : Integrable (fun x => ((√c)⁻¹ * x + -((1 + c) / √c)) ^ m * x ^ 1) (mpMeasure c) := by
    have h := integrable_of_supp (mpMeasure_supp c)
      (g := fun x : ℝ => ((((√c)⁻¹ * x + -((1 + c) / √c)) ^ m * x ^ 1 : ℝ) : ℂ)) (by fun_prop)
    exact h.re
  rw [mpMeasure] at hi ⊢
  have hd : ∀ x ∈ Icc a b, 0 ≤ √((b - x) * (x - a)) / (2 * Real.pi * c * x) := fun x hx => by
    have : 0 ≤ x := (sq_nonneg _).trans hx.1
    positivity
  have hmeas : Measurable fun x => Real.toNNReal (√((b - x) * (x - a)) / (2 * Real.pi * c * x)) := by
    fun_prop
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure, integral_smul_measure,
    integral_dirac, integral_scMeasure]
  have h1 := integral_withDensity_eq_integral_smul (μ := volume.restrict (Icc a b)) hmeas
    (fun x => ((√c)⁻¹ * x + -((1 + c) / √c)) ^ m * x ^ 1)
  have h2 : ∫ x in Icc a b, Real.toNNReal (√((b - x) * (x - a)) / (2 * Real.pi * c * x)) •
      (((√c)⁻¹ * x + -((1 + c) / √c)) ^ m * x ^ 1) =
      ∫ x in Icc a b, ((√c)⁻¹ * x + -((1 + c) / √c)) ^ m *
        (√((b - x) * (x - a)) / (2 * Real.pi * c)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (hd x hx), smul_eq_mul]
    rcases eq_or_ne x 0 with h0 | h0
    · have : x - a = 0 := by
        have h3 : a ≤ x := hx.1
        have h4 : 0 ≤ a := sq_nonneg _
        rw [h0] at h3 ⊢; linarith
      rw [this]; simp
    · have := hc.ne'
      field_simp
  have h3 := intervalIntegral.integral_comp_mul_add (a := -2) (b := 2)
    (fun x => ((√c)⁻¹ * x + -((1 + c) / √c)) ^ m * (√((b - x) * (x - a)) / (2 * Real.pi * c)))
    hs.ne' (1 + c)
  have e1 : √c * -2 + (1 + c) = a := by rw [ha]; nlinarith
  have e2 : √c * 2 + (1 + c) = b := by rw [hb]; nlinarith
  rw [e1, e2, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at h3
  refine (congrArg₂ (· + ·) (h1.trans h2) (by simp : _ = (0 : ℝ))).trans ?_
  rw [add_zero]
  have h4 := congrArg (√c * ·) h3
  simp only [smul_eq_mul, mul_inv_cancel_left₀ hs.ne'] at h4
  rw [← h4, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  have e3 : (b - (√c * y + (1 + c))) * (√c * y + (1 + c) - a) = √c ^ 2 * (4 - y ^ 2) := by
    rw [← e1, ← e2]; ring
  have e4 : (√c)⁻¹ * (√c * y + (1 + c)) + -((1 + c) / √c) = y := by field_simp; ring
  simp only [e3, e4, Semicircle.density]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  nth_rewrite 3 [← hs2]
  field_simp

/-- **No semialgebraic function of finitely many uniform variables has a Marchenko–Pastur law with
algebraic parameter.** -/
theorem cubeLaw_ne_mp {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : SemialgOnCube φ) {c : ℝ} (hc : 0 < c)
    (hcQ : IsAlgebraic ℚ c) : cubeLaw φ ≠ mpMeasure c := fun h => by
  have : IsFiniteMeasure (mpMeasure c) := h ▸ inferInstance
  have hsQ : IsAlgebraic ℚ √c := IsAlgebraic.of_pow (n := 2) (by norm_num)
    (by rwa [Real.sq_sqrt hc.le])
  have hsupp := mpMeasure_supp c
  obtain ⟨P, hP⟩ := exists_pair_of_cubeLaw hφ h (integrable_pow_of_supp hsupp)
    (a := (√c)⁻¹) (b := -((1 + c) / √c)) hsQ.inv
    (((isAlgebraic_one.add hcQ).mul hsQ.inv).neg) 1
  exact scMeasure_not_moment ⟨P, fun m => by rw [hP, integral_mpMeasure hc]⟩

end SemialgMoments

end
