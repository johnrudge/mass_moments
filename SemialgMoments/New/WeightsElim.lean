module

public import SemialgMoments.Disc
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Elimination: the exceptional sets are closed and defined over `ℚ` (paper, `lem:Xd`)

Let `F_m`, `m ≥ 1`, be polynomials in unknowns `c` with coefficients in `ℚ[P]`, homogeneous of degree
`m` in `c`. The set of parameters `θ ∈ ℂᴾ` for which the `F_m(θ,·)` have a common zero `c ≠ 0` is the
zero set of finitely many polynomials over `ℚ` (`elim_closed`). Instead of the closedness of the
projection from projective space we use: there is no common zero `c ≠ 0` if and only if, for some `N`,
the multiples `c^t F_m` span all forms of degree `N` (Nullstellensatz), and this is the
non-vanishing of a minor.
-/

open MvPolynomial

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {σ P : Type*} [Fintype σ]

open Classical in
/-- The exponents of total degree `N`, as a finite set. -/
def monFin (σ : Type*) [Fintype σ] (N : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.univ : Finset σ).finsuppAntidiag N

/-- The exponents of total degree `N`. -/
abbrev Mon (σ : Type*) [Fintype σ] (N : ℕ) := {s : σ →₀ ℕ // s ∈ monFin σ N}

theorem mon_sum {N : ℕ} (s : Mon σ N) : ∑ i, (s : σ →₀ ℕ) i = N := by
  classical
  exact (Finset.mem_finsuppAntidiag.1 s.2).1

theorem mem_mon {N : ℕ} {s : σ →₀ ℕ} (h : ∑ i, s i = N) : s ∈ monFin σ N := by
  classical
  exact Finset.mem_finsuppAntidiag.2 ⟨h, Finset.subset_univ _⟩

theorem finsupp_degree_eq (s : σ →₀ ℕ) : s.degree = ∑ i, s i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi

/-- A form which vanishes at `c`, as a relation between the monomials of degree `N` at `c`. -/
theorem sum_mon_eq_zero {p : MvPolynomial σ ℂ} {e : ℕ} (hp : p.IsHomogeneous e) {c : σ → ℂ}
    (h0 : eval c p = 0) (N : ℕ) :
    ∑ s : Mon σ N, AddMonoidAlgebra.coeff p s * ∏ i, c i ^ (s : σ →₀ ℕ) i = 0 := by
  classical
  by_cases he : e = N
  · subst he
    rw [Finset.sum_coe_sort (monFin σ e)
      fun s => AddMonoidAlgebra.coeff p s * ∏ i, c i ^ s i, ← h0, eval_eq']
    refine (Finset.sum_subset (fun s hs => ?_) fun s _ hs => ?_).symm
    · refine mem_mon ?_
      rw [← finsupp_degree_eq]
      by_contra h
      exact mem_support_iff.1 hs (hp.coeff_eq_zero h)
    · rw [notMem_support_iff.1 hs, zero_mul]
  · refine Finset.sum_eq_zero fun s _ => ?_
    rw [hp.coeff_eq_zero (by rw [finsupp_degree_eq, mon_sum]; exact Ne.symm he), zero_mul]

/-- The coefficient vector in degree `N`. -/
def monVec (σ : Type*) [Fintype σ] (N : ℕ) : MvPolynomial σ ℂ →ₗ[ℂ] (Mon σ N → ℂ) :=
  LinearMap.pi fun s => lcoeff (R := ℂ) (s : σ →₀ ℕ)

theorem monVec_apply (N : ℕ) (p : MvPolynomial σ ℂ) (s : Mon σ N) :
    monVec σ N p s = AddMonoidAlgebra.coeff p s := rfl

/-- If the forms `p_j` have no common zero `c ≠ 0`, then in some degree `N` their multiples by
monomials span everything. -/
theorem exists_span_top {J : Type*} (p : J → MvPolynomial σ ℂ)
    (h : ∀ c : σ → ℂ, (∀ j, eval c (p j) = 0) → c = 0) :
    ∃ N, Submodule.span ℂ (Set.range fun q : J × (σ →₀ ℕ) => monVec σ N (monomial q.2 1 * p q.1)) =
      ⊤ := by
  classical
  let I : Ideal (MvPolynomial σ ℂ) := Ideal.span (Set.range p)
  have h1 : ∀ i : σ, ∃ k, (X i : MvPolynomial σ ℂ) ^ k ∈ I := by
    intro i
    have h2 : (X i : MvPolynomial σ ℂ) ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
      intro c hc
      have h3 : c = 0 := h c fun j => by
        have := (mem_zeroLocus_iff.1 hc) (p j) (Ideal.subset_span ⟨j, rfl⟩)
        rwa [aeval_eq_eval] at this
      rw [aeval_X, h3]; rfl
    exact h2
  choose k hk using h1
  let K := ∑ i, k i
  have hK : ∀ i, (X i : MvPolynomial σ ℂ) ^ K ∈ I := fun i => by
    rw [show K = K - k i + k i from
      (Nat.sub_add_cancel (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))).symm, pow_add]
    exact I.mul_mem_left _ (hk i)
  refine ⟨Fintype.card σ * K + 1, ?_⟩
  set N := Fintype.card σ * K + 1 with hN
  set W := Submodule.span ℂ
    (Set.range fun q : J × (σ →₀ ℕ) => monVec σ N (monomial q.2 1 * p q.1)) with hW
  have h4 : ∀ x ∈ I, ∀ q : MvPolynomial σ ℂ, monVec σ N (q * x) ∈ W := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∀ q : MvPolynomial σ ℂ, monVec σ N (q * x) ∈ W)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩ q
      rw [q.as_sum, Finset.sum_mul, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      have : monomial t (AddMonoidAlgebra.coeff q t) * p j =
          AddMonoidAlgebra.coeff q t • (monomial t 1 * p j) := by
        rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
      change monVec σ N (monomial t (AddMonoidAlgebra.coeff q t) * p j) ∈ W
      rw [this, map_smul]
      exact W.smul_mem _ (Submodule.subset_span ⟨(j, t), rfl⟩)
    · intro q; rw [mul_zero, map_zero]; exact W.zero_mem
    · intro x y _ _ hx hy q; rw [mul_add, map_add]; exact W.add_mem (hx q) (hy q)
    · intro a x _ hx q; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  rw [eq_top_iff, ← (Pi.basisFun ℂ (Mon σ N)).span_eq, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, K ≤ (s : σ →₀ ℕ) i := by
    by_contra hcon
    push Not at hcon
    have h5 := Finset.sum_le_card_nsmul Finset.univ (fun i => (s : σ →₀ ℕ) i) K
      fun i _ => (hcon i).le
    rw [mon_sum, Finset.card_univ, smul_eq_mul] at h5
    omega
  have h6 := h4 _ (hK i) (monomial ((s : σ →₀ ℕ) - Finsupp.single i K) 1)
  have h7 : (monomial ((s : σ →₀ ℕ) - Finsupp.single i K) 1 * X i ^ K : MvPolynomial σ ℂ) =
      monomial (s : σ →₀ ℕ) 1 := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)]
  rw [h7] at h6
  have h8 : Pi.basisFun ℂ (Mon σ N) s = monVec σ N (monomial (s : σ →₀ ℕ) 1) := by
    funext t
    rw [monVec_apply, coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
    simp only [Subtype.ext_iff, eq_comm]
  rw [h8]; exact h6

/-- A spanning family of vectors in `ℂ^κ` contains a non-zero `κ × κ` minor. -/
theorem exists_det_ne_zero {κ ι : Type*} [Fintype κ] [DecidableEq κ] (v : ι → κ → ℂ)
    (h : Submodule.span ℂ (Set.range v) = ⊤) :
    ∃ φ : κ → ι, (Matrix.of fun i => v (φ i)).det ≠ 0 := by
  obtain ⟨κ', a, -, h1, h2⟩ := exists_linearIndependent' ℂ v
  let b := Module.Basis.mk h2 (by rw [h1, h])
  let e : κ ≃ κ' := (Pi.basisFun ℂ κ).indexEquiv b
  refine ⟨a ∘ e, ?_⟩
  have h3 : LinearIndependent ℂ (Matrix.of fun i => v ((a ∘ e) i)).row := h2.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit] at h3
  exact ((Matrix.isUnit_iff_isUnit_det _).1 h3).ne_zero

/-- Specialisation of the parameters. -/
def spP (θ : P → ℂ) : MvPolynomial P ℚ →+* ℂ :=
  (aeval θ : MvPolynomial P ℚ →ₐ[ℚ] ℂ).toRingHom

theorem spP_apply (θ : P → ℂ) (q : MvPolynomial P ℚ) : spP θ q = aeval θ q := rfl

/-- The minors: polynomials over `ℚ` in the parameters. -/
def elimMinor (F : ℕ → MvPolynomial σ (MvPolynomial P ℚ)) (N : ℕ)
    (φ : Mon σ N → {m : ℕ // 1 ≤ m} × (σ →₀ ℕ)) : MvPolynomial P ℚ := by
  classical
  exact (Matrix.of fun i (j : Mon σ N) =>
    AddMonoidAlgebra.coeff (monomial (φ i).2 1 * F (φ i).1) (j : σ →₀ ℕ)).det

theorem elimMinor_spec (F : ℕ → MvPolynomial σ (MvPolynomial P ℚ)) (N : ℕ)
    (φ : Mon σ N → {m : ℕ // 1 ≤ m} × (σ →₀ ℕ)) (θ : P → ℂ) :
    aeval θ (elimMinor F N φ) = by
      classical
      exact (Matrix.of fun i =>
        monVec σ N (monomial (φ i).2 1 * map (spP θ) (F (φ i).1))).det := by
  classical
  rw [← spP_apply, elimMinor, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, monVec_apply]
  rw [← coeff_map, map_mul, map_monomial, map_one]

/-- `θ` is exceptional: the forms `F_m(θ,·)`, `m ≥ 1`, have a common zero `c ≠ 0`. -/
def ElimSet (F : ℕ → MvPolynomial σ (MvPolynomial P ℚ)) : Set (P → ℂ) :=
  {θ | ∃ c : σ → ℂ, c ≠ 0 ∧ ∀ m ≥ 1, eval c (map (spP θ) (F m)) = 0}

theorem mem_elimSet_iff {F : ℕ → MvPolynomial σ (MvPolynomial P ℚ)}
    (hF : ∀ m, (F m).IsHomogeneous m) (θ : P → ℂ) :
    θ ∈ ElimSet F ↔ ∀ N φ, aeval θ (elimMinor F N φ) = 0 := by
  classical
  constructor
  · rintro ⟨c, hc, h⟩ N φ
    rw [elimMinor_spec]
    by_contra hdet
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    have h1 : (Matrix.of fun i => monVec σ N (monomial (φ i).2 1 * map (spP θ) (F (φ i).1))).mulVec
        (fun s : Mon σ N => ∏ i, c i ^ (s : σ →₀ ℕ) i) = 0 := by
      funext j
      refine sum_mon_eq_zero (((isHomogeneous_monomial (1 : ℂ) rfl).mul ((hF _).map _))) ?_ N
      rw [map_mul, h _ (φ j).1.2, mul_zero]
    have h2 := Matrix.eq_zero_of_mulVec_eq_zero hdet h1
    have h3 := congrFun h2 ⟨Finsupp.single i N, mem_mon (by
      rw [← finsupp_degree_eq, Finsupp.degree_single])⟩
    change ∏ j, c j ^ (Finsupp.single i N) j = 0 at h3
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 h3
    by_cases hij : i = j
    · subst hij
      rw [Finsupp.single_eq_same] at hj
      exact hi (eq_zero_of_pow_eq_zero hj)
    · rw [Finsupp.single_eq_of_ne (Ne.symm hij), pow_zero] at hj; exact one_ne_zero hj
  · intro h
    by_contra hθ
    obtain ⟨N, hN⟩ := exists_span_top (fun m : {m : ℕ // 1 ≤ m} => map (spP θ) (F m)) (fun c hc => by
      by_contra h0; exact hθ ⟨c, h0, fun m hm => hc ⟨m, hm⟩⟩)
    obtain ⟨φ, hφ⟩ := exists_det_ne_zero _ hN
    exact hφ (by rw [← h N φ, elimMinor_spec])

/-- **Elimination.** The exceptional set is the zero set of finitely many polynomials over `ℚ`. -/
theorem elim_closed [Finite P] {F : ℕ → MvPolynomial σ (MvPolynomial P ℚ)}
    (hF : ∀ m, (F m).IsHomogeneous m) :
    ∃ T : Finset (MvPolynomial P ℚ), ElimSet F = {θ | ∀ Q ∈ T, aeval θ Q = 0} := by
  classical
  let D : Set (MvPolynomial P ℚ) :=
    Set.range fun q : Σ N, (Mon σ N → {m : ℕ // 1 ≤ m} × (σ →₀ ℕ)) => elimMinor F q.1 q.2
  obtain ⟨T, hTD, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset D).1
    (IsNoetherian.noetherian (Ideal.span D))
  refine ⟨T, Set.ext fun θ => ?_⟩
  rw [mem_elimSet_iff hF]
  constructor
  · intro h Q hQ
    obtain ⟨q, rfl⟩ := hTD hQ
    exact h q.1 q.2
  · intro h N φ
    have h1 : Ideal.span (T : Set (MvPolynomial P ℚ)) ≤ RingHom.ker (spP θ) :=
      Ideal.span_le.2 fun Q hQ => h Q hQ
    have h2 : elimMinor F N φ ∈ Ideal.span (T : Set (MvPolynomial P ℚ)) := by
      have : elimMinor F N φ ∈ Ideal.span D := Ideal.subset_span ⟨⟨N, φ⟩, rfl⟩
      change _ ∈ Submodule.span _ _
      rw [← hT]; exact this
    exact h1 h2

/-- **Finite determination.** The equations `F_m = 0`, `1 ≤ m ≤ N`, imply all others, with `N`
independent of the parameters. -/
theorem elim_finite [Finite P] (F : ℕ → MvPolynomial σ (MvPolynomial P ℚ)) :
    ∃ N, ∀ (θ : P → ℂ) (c : σ → ℂ),
      (∀ m, 1 ≤ m → m ≤ N → eval c (map (spP θ) (F m)) = 0) →
        ∀ m ≥ 1, eval c (map (spP θ) (F m)) = 0 := by
  let J : ℕ →o Ideal (MvPolynomial σ (MvPolynomial P ℚ)) :=
    ⟨fun N => Ideal.span (F '' Set.Icc 1 N), fun N N' h =>
      Ideal.span_mono (Set.image_mono (Set.Icc_subset_Icc_right h))⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2
    (inferInstance : IsNoetherianRing (MvPolynomial σ (MvPolynomial P ℚ))) J
  refine ⟨N, fun θ c h m hm => ?_⟩
  have h1 : J N ≤ RingHom.ker ((eval c).comp (map (spP θ))) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj.1 hj.2
  have h2 : F m ∈ J N := by
    rw [hN (max N m) (le_max_left _ _)]
    exact Ideal.subset_span ⟨m, ⟨hm, le_max_right _ _⟩, rfl⟩
  exact h1 h2

/-! ### Powers of the general polynomial -/

section

variable {τ : Type*} (S : Finset (τ →₀ ℕ)) (u : ℕ → (τ →₀ ℕ) → MvPolynomial P ℚ)

/-- The general polynomial with support in `S`. -/
def genG (R : Type*) [CommRing R] : MvPolynomial τ (MvPolynomial S R) :=
  ∑ s : S, monomial (s : τ →₀ ℕ) (X s)

/-- `Λ_m(f_c^m)`, where `Λ_m(x^β) = u m β`. -/
def genF (m : ℕ) : MvPolynomial S (MvPolynomial P ℚ) :=
  func (fun β => C (u m β)) (genG S (MvPolynomial P ℚ) ^ m)

theorem coeff_genG_pow_isHomogeneous (R : Type*) [CommRing R] (m : ℕ) (β : τ →₀ ℕ) :
    (AddMonoidAlgebra.coeff (genG S R ^ m) β).IsHomogeneous m := by
  classical
  have h1 : ∀ β, (AddMonoidAlgebra.coeff (genG S R) β).IsHomogeneous 1 := by
    intro β
    rw [genG, coeff_sum]
    refine IsHomogeneous.sum _ _ _ fun s _ => ?_
    rw [coeff_monomial]
    split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  induction m generalizing β with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    exact IsHomogeneous.sum _ _ _ fun q _ => (ih q.1).mul (h1 q.2)

theorem genF_isHomogeneous (m : ℕ) : (genF S u m).IsHomogeneous m := by
  refine IsHomogeneous.sum _ _ _ fun β _ => ?_
  simpa using (coeff_genG_pow_isHomogeneous S _ m β).mul (isHomogeneous_C S (u m β))

/-- `f_c`. -/
def genf (c : S → ℂ) : MvPolynomial τ ℂ := ∑ s : S, monomial (s : τ →₀ ℕ) (c s)

theorem eval_genF (θ : P → ℂ) (c : S → ℂ) (m : ℕ) :
    eval c (map (spP θ) (genF S u m)) = func (fun β => aeval θ (u m β)) (genf S c ^ m) := by
  let ψ : MvPolynomial S (MvPolynomial P ℚ) →+* ℂ := (eval c).comp (map (spP θ))
  have h1 := func_map ψ (fun β => (C (u m β) : MvPolynomial S (MvPolynomial P ℚ)))
    (genG S (MvPolynomial P ℚ) ^ m)
  change ψ _ = _
  rw [genF, ← h1, map_pow]
  congr 1
  · funext β
    simp only [ψ, RingHom.comp_apply, map_C, eval_C]; rfl
  · congr 1
    simp only [genG, genf, map_sum, map_monomial]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ψ, RingHom.comp_apply, map_X, eval_X]

theorem coeff_genf (c : S → ℂ) (s : S) : AddMonoidAlgebra.coeff (genf S c) (s : τ →₀ ℕ) = c s := by
  classical
  rw [genf, coeff_sum, Finset.sum_eq_single s]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro t _ ht; rw [coeff_monomial, ite_eq_right fun h => ht (Subtype.ext h)]
  · simp

theorem genf_support (c : S → ℂ) : (genf S c).support ⊆ S := by
  classical
  intro β hβ
  by_contra h
  refine mem_support_iff.1 hβ ?_
  rw [genf, coeff_sum]
  exact Finset.sum_eq_zero fun s _ => by
    rw [coeff_monomial, ite_eq_right fun h' : (s : τ →₀ ℕ) = β => h (h' ▸ s.2)]

theorem genf_coeff {f : MvPolynomial τ ℂ} (hf : f.support ⊆ S) :
    genf S (fun s => AddMonoidAlgebra.coeff f s) = f := by
  classical
  rw [genf, Finset.sum_coe_sort S fun s => monomial s (AddMonoidAlgebra.coeff f s)]
  conv_rhs => rw [f.as_sum]
  exact (Finset.sum_subset hf fun s _ hs => by rw [notMem_support_iff.1 hs, monomial_zero]).symm

/-- The parameters `θ` for which some `f ≠ 0` with support in `S` has `Λ_{m,θ}(f^m) = 0` for all
`m ≥ 1` form the zero set of finitely many polynomials over `ℚ`. -/
theorem exceptional_closed [Finite P] :
    ∃ T : Finset (MvPolynomial P ℚ),
      {θ : P → ℂ | ∃ f : MvPolynomial τ ℂ, f ≠ 0 ∧ f.support ⊆ S ∧
        ∀ m ≥ 1, func (fun β => aeval θ (u m β)) (f ^ m) = 0} = {θ | ∀ Q ∈ T, aeval θ Q = 0} := by
  obtain ⟨T, hT⟩ := elim_closed (F := genF S u) (genF_isHomogeneous S u)
  refine ⟨T, ?_⟩
  rw [← hT]
  ext θ
  constructor
  · rintro ⟨f, hf0, hf, h⟩
    refine ⟨fun s => AddMonoidAlgebra.coeff f s, fun h0 => hf0 ?_, fun m hm => ?_⟩
    · rw [← genf_coeff S hf, h0]; simp [genf]
    · rw [eval_genF, genf_coeff S hf]; exact h m hm
  · rintro ⟨c, hc, h⟩
    refine ⟨genf S c, fun h0 => hc (funext fun s => ?_), genf_support S c, fun m hm => ?_⟩
    · rw [← coeff_genf S c s, h0]; rfl
    · rw [← eval_genF]; exact h m hm

/-- The number of moments needed is independent of the parameters. -/
theorem exceptional_finite [Finite P] :
    ∃ N, ∀ (θ : P → ℂ) (f : MvPolynomial τ ℂ), f.support ⊆ S →
      (∀ m, 1 ≤ m → m ≤ N → func (fun β => aeval θ (u m β)) (f ^ m) = 0) →
        ∀ m ≥ 1, func (fun β => aeval θ (u m β)) (f ^ m) = 0 := by
  obtain ⟨N, hN⟩ := elim_finite (genF S u)
  refine ⟨N, fun θ f hf h m hm => ?_⟩
  have := hN θ (fun s => AddMonoidAlgebra.coeff f s) (fun m h1 h2 => by
    rw [eval_genF, genf_coeff S hf]; exact h m h1 h2) m hm
  rwa [eval_genF, genf_coeff S hf] at this

end

end SemialgMoments

end
