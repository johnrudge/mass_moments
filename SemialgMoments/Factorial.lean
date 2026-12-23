module

public import SemialgMoments.Polytope
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The factorial functional on (multi-)homogeneous polynomials (paper, `thm:factorial`)

We integrate over a product of solid simplices `{τ ≥ 0, Σ τ ≤ 1}`, parametrised by a cube
("stick breaking"). The moments are computed from the Beta integral.
-/

open MeasureTheory MvPolynomial
open scoped Nat

@[expose] public section

namespace SemialgMoments

/-! ### Trusted definitions -/

/-- The linear functional `L` with `L(x^α) = ∏ αᵢ!`. -/
noncomputable def factorialL (σ : Type*) [Fintype σ] : MvPolynomial σ ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials σ ℂ).constr ℂ fun α => ((∏ i, (α i)! : ℕ) : ℂ)

theorem factorialL_monomial {σ : Type*} [Fintype σ] (α : σ →₀ ℕ) (c : ℂ) :
    factorialL σ (monomial α c) = c * ∏ i, ((α i)! : ℂ) := by
  have h : factorialL σ (monomial α 1) = ∏ i, ((α i)! : ℂ) := by
    have := (MvPolynomial.basisMonomials σ ℂ).constr_basis ℂ
      (fun α => ((∏ i, (α i)! : ℕ) : ℂ)) α
    rw [coe_basisMonomials] at this
    rw [factorialL, this]
    push_cast
    rfl
  rw [← h, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-- `f` is homogeneous in the variables of each block `b` separately, of degree `d b`. -/
def IsBlockHomogeneous {k : ℕ} {n : Fin k → ℕ} (f : MvPolynomial (Σ b, Fin (n b)) ℂ)
    (d : Fin k → ℕ) : Prop :=
  ∀ α ∈ f.support, ∀ b, ∑ i, α ⟨b, i⟩ = d b

/-! ### Homogeneity -/

section

variable {k : ℕ} {n : Fin k → ℕ}

theorem IsBlockHomogeneous.mul {f g : MvPolynomial (Σ b, Fin (n b)) ℂ} {d e : Fin k → ℕ}
    (hf : IsBlockHomogeneous f d) (hg : IsBlockHomogeneous g e) :
    IsBlockHomogeneous (f * g) (d + e) := by
  classical
  intro α hα b
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (support_mul f g hα)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, hf β hβ b, hg γ hγ b, Pi.add_apply]

theorem isBlockHomogeneous_one : IsBlockHomogeneous (1 : MvPolynomial (Σ b, Fin (n b)) ℂ) 0 := by
  intro α hα b
  have : α = 0 := by
    by_contra h
    exact mem_support_iff.1 hα (by rw [coeff_one, ite_eq_right (Ne.symm h)])
  simp [this]

theorem IsBlockHomogeneous.pow {f : MvPolynomial (Σ b, Fin (n b)) ℂ} {d : Fin k → ℕ}
    (hf : IsBlockHomogeneous f d) (m : ℕ) : IsBlockHomogeneous (f ^ m) (m • d) := by
  induction m with
  | zero => simpa using isBlockHomogeneous_one
  | succ m ih => rw [pow_succ, succ_nsmul]; exact ih.mul hf

end

/-! ### Beta integrals -/

theorem beta_nat (a b : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, (x : ℂ) ^ a * (1 - (x : ℂ)) ^ b = (a ! * b ! : ℂ) / (a + b + 1)! := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := a + 1) (t := b + 1)
    (by simp; positivity) (by simp; positivity)
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial] at h
  have e : (a + 1 + (b + 1) : ℂ) = ((a + b + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [e, Complex.Gamma_nat_eq_factorial] at h
  rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero _), h, mul_comm, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp

/-- Telescoping of the Beta integrals for one block. -/
theorem prod_beta (n : ℕ) (α : Fin n → ℕ) :
    ∏ j, (((α j)! * (∑ i with j < i, (α i + 1))! : ℂ) / (α j + ∑ i with j < i, (α i + 1) + 1)!) =
      (∏ j, ((α j)! : ℂ)) / (∑ j, (α j + 1))! := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : ∑ i : Fin (n + 1) with 0 < i, (α i + 1) = ∑ i : Fin n, (α i.succ + 1) := by
      rw [Finset.sum_filter, Fin.sum_univ_succ]; simp
    have h1 : ∀ j : Fin n, ∑ i : Fin (n + 1) with j.succ < i, (α i + 1) =
        ∑ i : Fin n with j < i, (α i.succ + 1) := by
      intro j
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]
    rw [Fin.prod_univ_succ, h0]
    simp only [h1]
    rw [ih fun i => α i.succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have e : α 0 + ∑ i : Fin n, (α i.succ + 1) + 1 = α 0 + 1 + ∑ i : Fin n, (α i.succ + 1) := by ring
    rw [e]
    have : ((∑ i : Fin n, (α i.succ + 1))! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp

/-! ### Stick breaking -/

section

variable {k : ℕ} {n : Fin k → ℕ}

/-- `∏_{j<i} (1 - x_j)` in the block of `i`. -/
noncomputable def stickR (i : Σ b, Fin (n b)) : MvPolynomial (Σ b, Fin (n b)) ℂ :=
  ∏ j with j < i.2, (1 - X ⟨i.1, j⟩)

/-- The stick breaking parametrisation of a product of solid simplices. -/
noncomputable def stick : MvPolynomial (Σ b, Fin (n b)) ℂ →ₐ[ℂ] MvPolynomial (Σ b, Fin (n b)) ℂ :=
  aeval fun i => X i * stickR i

/-- Its Jacobian determinant. -/
noncomputable def stickJ : MvPolynomial (Σ b, Fin (n b)) ℂ := ∏ i, stickR i

theorem eval_stick (p : MvPolynomial (Σ b, Fin (n b)) ℂ) (x : (Σ b, Fin (n b)) → ℂ) :
    eval x (stick p) = eval (fun i => x i * ∏ j with j < i.2, (1 - x ⟨i.1, j⟩)) p := by
  have h : ((eval x).comp (stick (n := n)).toRingHom) =
      eval (fun i => x i * ∏ j with j < i.2, (1 - x ⟨i.1, j⟩)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [stick]
    · intro i; simp [stick, stickR, map_prod]
  exact congrArg (fun f : MvPolynomial (Σ b, Fin (n b)) ℂ →+* ℂ => f p) h

/-- The inverse of stick breaking. -/
theorem stick_inverse {N : ℕ} (t : Fin N → ℂ) (ht : ∀ i, ∑ j with j < i, t j ≠ 1) :
    ∀ (m : ℕ) (i : Fin N), i.val = m →
      ∏ j with j < i, (1 - t j / (1 - ∑ l with l < j, t l)) = 1 - ∑ j with j < i, t j := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have : (Finset.univ.filter fun j : Fin N => j < i) = ∅ := by
      ext j; simp [Fin.lt_def, hi]
    simp [this]
  | succ m ih =>
    intro i hi
    let i' : Fin N := ⟨m, by omega⟩
    have : (Finset.univ.filter fun j : Fin N => j < i) =
        insert i' (Finset.univ.filter fun j : Fin N => j < i') := by
      ext j; simp [Fin.lt_def, hi, i', Fin.ext_iff]; omega
    rw [this, Finset.prod_insert (by simp), Finset.sum_insert (by simp), ih i' rfl]
    have h := sub_ne_zero.2 (ht i').symm
    field_simp
    ring

theorem stick_injective : Function.Injective (stick (n := n)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine MvPolynomial.funext_set (fun i => Metric.ball (0 : ℂ) (1 / (n i.1 + 1)))
    (fun i => infinite_of_mem_nhds 0 (Metric.ball_mem_nhds _ (by positivity))) fun t ht => ?_
  have ht' : ∀ i, ‖t i‖ < 1 / (n i.1 + 1) := fun i => by
    simpa using ht i (Set.mem_univ i)
  have hne : ∀ b (i : Fin (n b)), ∑ j with j < i, t ⟨b, j⟩ ≠ 1 := by
    intro b i h
    have h1 : ‖∑ j with j < i, t ⟨b, j⟩‖ ≤ ∑ j : Fin (n b), (1 / (n b + 1) : ℝ) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _).trans
        (Finset.sum_le_sum fun j _ => (ht' ⟨b, j⟩).le))
    rw [h, norm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div, le_div_iff₀ (by positivity)] at h1
    linarith
  have h := eval_stick p fun i => t i / (1 - ∑ l with l < i.2, t ⟨i.1, l⟩)
  rw [hp, map_zero] at h
  rw [map_zero, h]
  congr 2
  ext ⟨b, i⟩
  have h2 := stick_inverse (fun j => t ⟨b, j⟩) (hne b) i i rfl
  beta_reduce at h2 ⊢
  rw [h2, div_mul_cancel₀ _ (sub_ne_zero.2 (hne b i).symm)]

/-- Integration over the cube with index set `σ`. -/
noncomputable def cubeInt {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) : ℂ :=
  ∫ x in Set.Icc (0 : σ → ℝ) 1, eval (fun i => (x i : ℂ)) p

theorem cubeInt_integrable {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    IntegrableOn (fun x : σ → ℝ => eval (fun i => (x i : ℂ)) p) (Set.Icc 0 1) :=
  ((MvPolynomial.continuous_eval p).comp (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (continuous_apply i))).continuousOn.integrableOn_compact
    isCompact_Icc

theorem cubeInt_sum {σ ι : Type*} [Fintype σ] (s : Finset ι) (p : ι → MvPolynomial σ ℂ) :
    cubeInt (∑ i ∈ s, p i) = ∑ i ∈ s, cubeInt (p i) := by
  simp only [cubeInt, map_sum]
  exact integral_finsetSum _ fun i _ => cubeInt_integrable (p i)

theorem integral_cube_prod {σ : Type*} [Fintype σ] (f : σ → ℝ → ℂ) :
    ∫ x in Set.Icc (0 : σ → ℝ) 1, ∏ i, f i (x i) = ∏ i, ∫ x in Set.Icc (0 : ℝ) 1, f i x := by
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

theorem cubeInt_stick_monomial (α : (Σ b, Fin (n b)) →₀ ℕ) (c : ℂ) :
    cubeInt (stick (monomial α c) * stickJ) =
      c * (∏ i, ((α i)! : ℂ)) / ∏ b, ((∑ i, (α ⟨b, i⟩ + 1))! : ℂ) := by
  have h1 : ∀ x : (Σ b, Fin (n b)) → ℂ, eval x (stick (monomial α c) * stickJ) =
      c * ∏ i : Σ b, Fin (n b), (x i ^ α i * (1 - x i) ^ ∑ j with i.2 < j, (α ⟨i.1, j⟩ + 1)) := by
    intro x
    rw [map_mul, eval_stick, eval_monomial, mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), stickJ, map_prod, ← Finset.prod_mul_distrib]
    have h2 : ∀ i : Σ b, Fin (n b), eval x (stickR i) = ∏ j with j < i.2, (1 - x ⟨i.1, j⟩) := by
      intro i; simp [stickR, map_prod]
    simp only [h2, mul_pow, mul_assoc, ← pow_succ]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_sigma, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_comm' (by simp)
  rw [cubeInt]
  simp only [h1]
  rw [integral_const_mul, integral_cube_prod fun i (x : ℝ) =>
    (x : ℂ) ^ α i * (1 - (x : ℂ)) ^ ∑ j with i.2 < j, (α ⟨i.1, j⟩ + 1), mul_div_assoc]
  congr 1
  simp only [beta_nat]
  rw [Fintype.prod_sigma, Fintype.prod_sigma, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun b _ => prod_beta (n b) fun i => α ⟨b, i⟩

/-- The analogue of (eq:radial): for block homogeneous `p`, `L(p)` is the integral of `p` over the
product of solid simplices, up to non-zero factorials. -/
theorem factorialL_eq {p : MvPolynomial (Σ b, Fin (n b)) ℂ} {d : Fin k → ℕ}
    (hp : IsBlockHomogeneous p d) :
    factorialL _ p = (∏ b, ((d b + n b)! : ℂ)) * cubeInt (stick p * stickJ) := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.sum_mul, cubeInt_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [factorialL_monomial, cubeInt_stick_monomial]
  have : ∀ b, ∑ i, (α ⟨b, i⟩ + 1) = d b + n b := fun b => by
    rw [Finset.sum_add_distrib, hp α hα b]; simp
  simp only [this]
  rw [mul_div_cancel₀]
  exact Finset.prod_ne_zero_iff.2 fun b _ => by exact_mod_cast Nat.factorial_ne_zero _

/-- Transport of cube integrals to the index set `Fin N`. -/
theorem cubeInt_rename {σ : Type*} [Fintype σ] {N : ℕ} (e : σ ≃ Fin N) (p : MvPolynomial σ ℂ) :
    ∫ x in Set.Icc (0 : Fin N → ℝ) 1, evR (rename e p) x = cubeInt p := by
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) e
  have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun x => evR (rename e p) x) (Set.Icc 0 1)
  have ha : ∀ (x : σ → ℝ) i, MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) e x (e i) = x i :=
    fun x i => Equiv.piCongrLeft_apply_apply (fun _ : Fin N => ℝ) e x i
  rw [← h, cubeInt]
  congr 1
  · congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, ← e.forall_congr_right, ha, Pi.zero_apply,
      Pi.one_apply]
  · ext x
    rw [evR, eval_rename]
    congr 2
    ext i
    exact congrArg _ (ha x i)

/-- Paper, `thm:factorial`, first assertion, for variables divided into blocks. -/
theorem theorem_factorial_blocks (hP : PolyI) (f g : MvPolynomial (Σ b, Fin (n b)) ℂ)
    {d e : Fin k → ℕ} (hf : IsBlockHomogeneous f d) (hg : IsBlockHomogeneous g e) (hf0 : f ≠ 0)
    (hv : ∃ m₀, ∀ m ≥ m₀, factorialL _ (g * f ^ m) = 0) :
    ∀ m, factorialL _ (g * f ^ m) = 0 := by
  let E := Fintype.equivFin (Σ b, Fin (n b))
  let F : MvPolynomial (Fin (Fintype.card (Σ b, Fin (n b)))) ℂ := rename E (stick f)
  let H : MvPolynomial (Fin (Fintype.card (Σ b, Fin (n b)))) ℂ := rename E (stick g * stickJ)
  have key : ∀ m, factorialL _ (g * f ^ m) = 0 ↔
      polyMoment (r := 1) (n := fun _ => _) (fun _ => F) (fun _ => H) m = 0 := by
    intro m
    have h1 : polyMoment (r := 1) (n := fun _ => _) (fun _ => F) (fun _ => H) m =
        cubeInt (stick (g * f ^ m) * stickJ) := by
      rw [← cubeInt_rename E, polyMoment, Finset.univ_unique, Finset.sum_singleton]
      congr 1
      ext x
      simp only [evR, F, H, map_mul, map_pow]
      ring
    rw [h1, factorialL_eq (hg.mul (hf.pow m)), mul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.2 fun b _ => by exact_mod_cast Nat.factorial_ne_zero _
  simp only [key] at hv ⊢
  refine hP _ _ (fun _ => ?_) hv
  exact (map_ne_zero_iff _ (rename_injective _ E.injective)).2
    ((map_ne_zero_iff _ stick_injective).2 hf0)

/-- Paper, `thm:factorial`, second assertion, for variables divided into blocks. -/
theorem theorem_factorial_blocks_infinite (hP : PolyI) (f : MvPolynomial (Σ b, Fin (n b)) ℂ)
    {d : Fin k → ℕ} (hf : IsBlockHomogeneous f d) (hf0 : f ≠ 0) :
    {m : ℕ | factorialL _ (f ^ m) ≠ 0}.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have h := theorem_factorial_blocks hP f 1 hf isBlockHomogeneous_one hf0 ⟨M + 1, fun m hm => by
    by_contra hne
    rw [one_mul] at hne
    have := hM hne
    omega⟩ 0
  have h1 := factorialL_monomial (σ := Σ b, Fin (n b)) 0 1
  rw [pow_zero, one_mul, ← C_1, ← monomial_zero', h1] at h
  simp at h

end

/-! ### One block -/

theorem factorialL_rename {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ)
    (p : MvPolynomial σ ℂ) : factorialL τ (rename e p) = factorialL σ p := by
  have : (factorialL τ).comp (rename e : MvPolynomial σ ℂ →ₐ[ℂ] _).toLinearMap = factorialL σ := by
    refine (MvPolynomial.basisMonomials σ ℂ).ext fun α => ?_
    rw [coe_basisMonomials, LinearMap.comp_apply, AlgHom.toLinearMap_apply, rename_monomial,
      factorialL_monomial, factorialL_monomial, ← e.prod_comp]
    simp [Finsupp.mapDomain_equiv_apply]
  exact LinearMap.congr_fun this p

/-- The variables as a single block. -/
def oneBlock (n : ℕ) : Fin n ≃ Σ _ : Fin 1, Fin n :=
  (Equiv.uniqueSigma fun _ : Fin 1 => Fin n).symm

theorem isBlockHomogeneous_oneBlock {n : ℕ} {f : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) :
    IsBlockHomogeneous (rename (oneBlock n) f) (fun _ => d) := by
  classical
  intro α hα b
  rw [support_rename_of_injective (oneBlock n).injective, Finset.mem_image] at hα
  obtain ⟨β, hβ, rfl⟩ := hα
  have h := hf.degree_eq_sum_deg_support hβ
  have h' : ∑ i ∈ β.support, β i = ∑ i, β i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi
  change _ = d
  rw [h, h']
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain rfl : b = 0 := Subsingleton.elim _ _
  exact Finsupp.mapDomain_apply_of_injective (oneBlock n).injective β i

/-- Paper, `thm:factorial`: if `f ≠ 0` and `g` are homogeneous and `L(g f^m) = 0` for all large `m`,
then for all `m`; and `L(f^m) ≠ 0` for infinitely many `m`. -/
theorem theorem_factorial (hP : PolyI) {n d e : ℕ} (f g : MvPolynomial (Fin n) ℂ)
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) (hf0 : f ≠ 0) :
    ((∃ m₀, ∀ m ≥ m₀, factorialL _ (g * f ^ m) = 0) → ∀ m, factorialL _ (g * f ^ m) = 0) ∧
      {m : ℕ | factorialL _ (f ^ m) ≠ 0}.Infinite := by
  have h0 : rename (oneBlock n) f ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ (oneBlock n).injective)).2 hf0
  have h1 := theorem_factorial_blocks hP _ _ (isBlockHomogeneous_oneBlock hf)
    (isBlockHomogeneous_oneBlock hg) h0
  have h2 := theorem_factorial_blocks_infinite hP _ (isBlockHomogeneous_oneBlock hf) h0
  simp only [← map_pow, ← map_mul, factorialL_rename] at h1 h2
  exact ⟨h1, h2⟩

end SemialgMoments

end
