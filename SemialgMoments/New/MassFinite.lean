module

public import SemialgMoments.PolyFinite
public import SemialgMoments.Polytope
public import SemialgMoments.New.ProjDim
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Data.Sym.Card

/-!
# Finite determination, uniformly in polytopes (paper, Theorem 7.4)

* `polyfinite`: for all `n, d, d', r` there is an `N` such that for every union `A` of at most `r`
  non-degenerate simplices in `ℝⁿ` with pairwise disjoint interiors, every `h` of degree `≤ d'` with
  `∫_A h ≠ 0` and every `f ≠ 0` of degree `≤ d`, one has `∫_A f^m h ≠ 0` for some `1 ≤ m ≤ N`.
* `choose_le_of_determines`: for the cube, `h = 1` and degree `≤ d`, such an `N` satisfies
  `N ≥ (n+d choose n)`.
-/

open MeasureTheory Set MvPolynomial Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Functions which are polynomial in parameters -/

section Param

variable {σ : Type*} {n : ℕ}

/-- `Φ` is a polynomial function of the parameters `c ∈ ℂ^σ`. -/
def IsPolyFn (Φ : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, ∀ c, Φ c = eval c P

/-- The coefficients of the polynomials `g c ∈ ℂ[x₁,…,xₙ]` are polynomial functions of `c`. -/
def IsPolyFam (g : (σ → ℂ) → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ G : MvPolynomial (Fin n) (MvPolynomial σ ℂ), ∀ c, g c = map (eval c) G

theorem IsPolyFn.coord (s : σ) : IsPolyFn fun c : σ → ℂ => c s := ⟨X s, fun c => by simp⟩

theorem IsPolyFn.add {Φ Ψ : (σ → ℂ) → ℂ} (h1 : IsPolyFn Φ) (h2 : IsPolyFn Ψ) :
    IsPolyFn fun c => Φ c + Ψ c := by
  obtain ⟨P, hP⟩ := h1; obtain ⟨Q, hQ⟩ := h2
  exact ⟨P + Q, fun c => by beta_reduce; rw [hP, hQ, map_add]⟩

theorem IsPolyFn.sub {Φ Ψ : (σ → ℂ) → ℂ} (h1 : IsPolyFn Φ) (h2 : IsPolyFn Ψ) :
    IsPolyFn fun c => Φ c - Ψ c := by
  obtain ⟨P, hP⟩ := h1; obtain ⟨Q, hQ⟩ := h2
  exact ⟨P - Q, fun c => by beta_reduce; rw [hP, hQ, map_sub]⟩

theorem IsPolyFn.mul {Φ Ψ : (σ → ℂ) → ℂ} (h1 : IsPolyFn Φ) (h2 : IsPolyFn Ψ) :
    IsPolyFn fun c => Φ c * Ψ c := by
  obtain ⟨P, hP⟩ := h1; obtain ⟨Q, hQ⟩ := h2
  exact ⟨P * Q, fun c => by beta_reduce; rw [hP, hQ, map_mul]⟩

theorem IsPolyFn.sum {ι : Type*} (S : Finset ι) {Φ : ι → (σ → ℂ) → ℂ} (h : ∀ i, IsPolyFn (Φ i)) :
    IsPolyFn fun c => ∑ i ∈ S, Φ i c := by
  choose P hP using h
  exact ⟨∑ i ∈ S, P i, fun c => by simp_rw [hP, map_sum]⟩

theorem IsPolyFn.det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : (σ → ℂ) → Matrix ι ι ℂ}
    (h : ∀ i j, IsPolyFn fun c => M c i j) : IsPolyFn fun c => (M c).det := by
  choose P hP using h
  refine ⟨(Matrix.of P).det, fun c => ?_⟩
  rw [RingHom.map_det]
  have : M c = (eval c).mapMatrix (Matrix.of P) := by ext i j; simp [hP]
  rw [← this]

theorem IsPolyFam.C {Φ : (σ → ℂ) → ℂ} (h : IsPolyFn Φ) :
    IsPolyFam (n := n) fun c => MvPolynomial.C (Φ c) := by
  obtain ⟨P, hP⟩ := h
  exact ⟨MvPolynomial.C P, fun c => by beta_reduce; rw [map_C, hP]⟩

theorem IsPolyFam.const (p : MvPolynomial (Fin n) ℂ) : IsPolyFam (σ := σ) fun _ => p :=
  ⟨map MvPolynomial.C p, fun c => by
    rw [map_map, show (eval c).comp MvPolynomial.C = RingHom.id ℂ by ext; simp, map_id]⟩

theorem IsPolyFam.add {g k : (σ → ℂ) → MvPolynomial (Fin n) ℂ} (h1 : IsPolyFam g)
    (h2 : IsPolyFam k) : IsPolyFam fun c => g c + k c := by
  obtain ⟨P, hP⟩ := h1; obtain ⟨Q, hQ⟩ := h2
  exact ⟨P + Q, fun c => by beta_reduce; rw [hP, hQ, map_add]⟩

theorem IsPolyFam.mul {g k : (σ → ℂ) → MvPolynomial (Fin n) ℂ} (h1 : IsPolyFam g)
    (h2 : IsPolyFam k) : IsPolyFam fun c => g c * k c := by
  obtain ⟨P, hP⟩ := h1; obtain ⟨Q, hQ⟩ := h2
  exact ⟨P * Q, fun c => by beta_reduce; rw [hP, hQ, map_mul]⟩

theorem IsPolyFam.pow {g : (σ → ℂ) → MvPolynomial (Fin n) ℂ} (h1 : IsPolyFam g) (m : ℕ) :
    IsPolyFam fun c => g c ^ m := by
  obtain ⟨P, hP⟩ := h1
  exact ⟨P ^ m, fun c => by beta_reduce; rw [hP, map_pow]⟩

theorem IsPolyFam.sum {ι : Type*} (S : Finset ι) {g : ι → (σ → ℂ) → MvPolynomial (Fin n) ℂ}
    (h : ∀ i, IsPolyFam (g i)) : IsPolyFam fun c => ∑ i ∈ S, g i c := by
  choose P hP using h
  exact ⟨∑ i ∈ S, P i, fun c => by simp_rw [hP, map_sum]⟩

theorem IsPolyFam.prod {ι : Type*} (S : Finset ι) {g : ι → (σ → ℂ) → MvPolynomial (Fin n) ℂ}
    (h : ∀ i, IsPolyFam (g i)) : IsPolyFam fun c => ∏ i ∈ S, g i c := by
  choose P hP using h
  exact ⟨∏ i ∈ S, P i, fun c => by simp_rw [hP, map_prod]⟩

theorem integrableOn_evR' {S : Set (Fin n → ℝ)} (hS : IsCompact S) (p : MvPolynomial (Fin n) ℂ) :
    IntegrableOn (evR p) S := (continuous_evR p).continuousOn.integrableOn_compact hS

/-- Integration over a fixed compact set gives a polynomial function of the parameters. -/
theorem IsPolyFam.integral {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    {g : (σ → ℂ) → MvPolynomial (Fin n) ℂ} (h : IsPolyFam g) :
    IsPolyFn fun c => ∫ x in S, evR (g c) x := by
  obtain ⟨G, hG⟩ := h
  refine ⟨∑ s ∈ G.support, AddMonoidAlgebra.coeff G s *
    MvPolynomial.C (∫ x in S, evR (monomial s 1) x), fun c => ?_⟩
  have h1 : g c = ∑ s ∈ G.support, MvPolynomial.C (eval c (AddMonoidAlgebra.coeff G s)) *
      monomial s 1 := by
    rw [hG]
    conv_lhs => rw [G.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_monomial, C_mul_monomial, mul_one]
  have h2 : ∀ x : Fin n → ℝ, evR (g c) x =
      ∑ s ∈ G.support, eval c (AddMonoidAlgebra.coeff G s) * evR (monomial s 1) x := by
    intro x
    rw [h1, evR, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, eval_C]; rfl
  simp_rw [h2]
  rw [integral_finsetSum _ fun s _ => (integrableOn_evR' hS _).const_mul _, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, map_mul, eval_C]

/-- **Hilbert's basis theorem**: finitely many of a sequence of polynomial equations suffice. -/
theorem exists_finite_determination [Finite σ] (Φ : ℕ → (σ → ℂ) → ℂ) (hΦ : ∀ m, IsPolyFn (Φ m)) :
    ∃ N, ∀ c, (∀ m, 1 ≤ m → m ≤ N → Φ m c = 0) → ∀ m, 1 ≤ m → Φ m c = 0 := by
  choose P hP using hΦ
  let J : ℕ →o Ideal (MvPolynomial σ ℂ) :=
    ⟨fun N => Ideal.span (P '' Icc 1 N), fun N N' h =>
      Ideal.span_mono (image_mono (Icc_subset_Icc_right h))⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2
    (inferInstance : IsNoetherianRing (MvPolynomial σ ℂ)) J
  refine ⟨N, fun c hc m hm => ?_⟩
  have h1 : J N ≤ RingHom.ker (eval c) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    change eval c (P m) = 0
    rw [← hP]; exact hc m hm.1 hm.2
  have h2 : P m ∈ J N := by
    rw [hN (max N m) (le_max_left _ _)]
    exact Ideal.subset_span ⟨m, ⟨hm, le_max_right _ _⟩, rfl⟩
  rw [hP]; exact h1 h2

/-- The general polynomial with exponents at most `d` in each variable. -/
def genBox (n d : ℕ) (a : (Fin n → Fin (d + 1)) → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ e, monomial (Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ)) (a e)

/-- Every polynomial of degree at most `d` is of this form. -/
theorem exists_genBox {d : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f.totalDegree ≤ d) :
    ∃ a, genBox n d a = f := by
  classical
  refine ⟨fun e => AddMonoidAlgebra.coeff f (Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ)), ?_⟩
  have hinj : Function.Injective fun e : Fin n → Fin (d + 1) =>
      Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ) := fun e e' h => by
    funext j
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) j)
  rw [genBox, ← Finset.sum_image (s := Finset.univ) (g := fun e : Fin n → Fin (d + 1) =>
    Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ))
    (f := fun s => monomial s (AddMonoidAlgebra.coeff f s)) (fun _ _ _ _ h => hinj h)]
  conv_rhs => rw [f.as_sum]
  refine (Finset.sum_subset (fun s hs => ?_) fun s _ hs => ?_).symm
  · have h1 : ∀ j, s j < d + 1 := fun j => by
      have h2 := (Finsupp.le_degree j s).trans
        ((show s.degree ≤ f.totalDegree from le_totalDegree hs).trans hf)
      omega
    refine Finset.mem_image.2 ⟨fun j => ⟨s j, h1 j⟩, Finset.mem_univ _, ?_⟩
    ext j; simp
  · rw [notMem_support_iff.1 hs, monomial_zero]

/-- Substitution in the general polynomial. -/
theorem isPolyFam_genBox {m d : ℕ} {a : (σ → ℂ) → (Fin n → Fin (d + 1)) → ℂ}
    (ha : ∀ e, IsPolyFn fun c => a c e) {T : (σ → ℂ) → Fin n → MvPolynomial (Fin m) ℂ}
    (hT : ∀ j, IsPolyFam fun c => T c j) : IsPolyFam fun c => aeval (T c) (genBox n d (a c)) := by
  have : (fun c => aeval (T c) (genBox n d (a c))) = fun c =>
      ∑ e : Fin n → Fin (d + 1), MvPolynomial.C (a c e) * ∏ j, T c j ^ (e j : ℕ) := by
    funext c
    rw [genBox, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [this]
  exact IsPolyFam.sum _ fun e => (IsPolyFam.C (ha e)).mul (IsPolyFam.prod _ fun j => (hT j).pow _)

end Param

/-! ## Integrals over simplices -/

section Simplex

variable {n : ℕ}

/-- The vertices `0, e₁, …, eₙ` of the standard simplex. -/
def stdVert (n : ℕ) : Fin (n + 1) → (Fin n → ℝ) := Fin.cons 0 fun l => Pi.single l 1

/-- The standard simplex. -/
def stdSimp (n : ℕ) : Set (Fin n → ℝ) := convexHull ℝ (range (stdVert n))

theorem isCompact_stdSimp (n : ℕ) : IsCompact (stdSimp n) :=
  (finite_range _).isCompact_convexHull ℝ

/-- The matrix with rows `V_l - V_0`. -/
def edgeMat (V : Fin (n + 1) → (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l j => V l.succ j - V 0 j

/-- The affine map which sends the standard simplex to the simplex with vertices `V`. -/
def simpMap (V : Fin (n + 1) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j => V 0 j + ∑ l, x l * edgeMat V l j

theorem simpMap_eq (V : Fin (n + 1) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    simpMap V x = Matrix.toLin' (edgeMat V).transpose x + V 0 := by
  ext j
  simp [simpMap, Matrix.mulVec, dotProduct, add_comm, mul_comm]

theorem image_stdSimp (V : Fin (n + 1) → (Fin n → ℝ)) :
    simpMap V '' stdSimp n = convexHull ℝ (range V) := by
  let T : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    (Matrix.toLin' (edgeMat V).transpose).toAffineMap + AffineMap.const ℝ _ (V 0)
  have hT : simpMap V = T := by funext x; rw [simpMap_eq]; rfl
  rw [hT, stdSimp, AffineMap.image_convexHull, ← range_comp, ← hT]
  congr 2
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · ext j; simp [simpMap, stdVert]
  · ext j; simp [simpMap, stdVert, edgeMat, Pi.single_apply]

theorem edgeMat_det_ne_zero {V : Fin (n + 1) → (Fin n → ℝ)} (hV : AffineIndependent ℝ V) :
    (edgeMat V).det ≠ 0 := by
  have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ V 0).1 hV
  have h2 : LinearIndependent ℝ (edgeMat V).row :=
    h1.comp (fun l : Fin n => (⟨l.succ, Fin.succ_ne_zero l⟩ : {x : Fin (n + 1) // x ≠ 0}))
      fun a b h => Fin.succ_injective _ (Subtype.ext_iff.1 h)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h2)).ne_zero

theorem integral_simplex {V : Fin (n + 1) → (Fin n → ℝ)} (hV : AffineIndependent ℝ V)
    (φ : (Fin n → ℝ) → ℂ) : ∫ x in convexHull ℝ (range V), φ x =
      (|(edgeMat V).det| : ℝ) * ∫ x in stdSimp n, φ (simpMap V x) := by
  have hdet := edgeMat_det_ne_zero hV
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (edgeMat V).transpose)
  have hLd : L.det = (edgeMat V).det := by
    rw [← Matrix.det_transpose, ← LinearMap.det_toLin']; rfl
  have hinj : Function.Injective (simpMap V) := by
    intro x y hxy
    rw [simpMap_eq, simpMap_eq, add_left_inj] at hxy
    have h1 : IsUnit (edgeMat V).transpose.det := by
      rw [Matrix.det_transpose]; exact hdet.isUnit
    exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 h1)
      (by simpa using hxy)
  rw [← image_stdSimp, integral_image_eq_integral_abs_det_fderiv_smul volume
    (isCompact_stdSimp n).measurableSet (f' := fun _ => L) (fun x _ => ?_) hinj.injOn, hLd]
  · simp_rw [Complex.real_smul]; exact integral_const_mul _ _
  · have : simpMap V = fun x => L x + V 0 := by funext x; rw [simpMap_eq]; rfl
    rw [this]
    exact (L.hasFDerivAt.add_const _).hasFDerivWithinAt

/-- The components of the affine map as polynomials. -/
def simpPoly (W : Fin (n + 1) → Fin n → ℂ) (j : Fin n) : MvPolynomial (Fin n) ℂ :=
  C (W 0 j) + ∑ l, C (W l.succ j - W 0 j) * X l

theorem evR_simpPoly (V : Fin (n + 1) → (Fin n → ℝ)) (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) :
    evR (aeval (simpPoly fun k j => (V k j : ℂ)) p) x = evR p (simpMap V x) := by
  rw [evR, evR]
  have h : (eval fun i => (x i : ℂ)).comp
      (aeval (R := ℂ) (simpPoly fun k j => (V k j : ℂ))).toRingHom =
      eval fun i => (simpMap V x i : ℂ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro j
      simp [simpPoly, simpMap, edgeMat, mul_comm]
  exact congrArg (fun g : MvPolynomial (Fin n) ℂ →+* ℂ => g p) h

/-- The integral over a union of convex compact sets with disjoint interiors. -/
theorem integral_iUnion_convex {k : ℕ} {S : Fin k → Set (Fin n → ℝ)} (hS : ∀ i, IsCompact (S i))
    (hc : ∀ i, Convex ℝ (S i)) (hd : Pairwise (Function.onFun Disjoint fun i => interior (S i)))
    {φ : (Fin n → ℝ) → ℂ} (hφ : Continuous φ) :
    ∫ x in ⋃ i, S i, φ x = ∑ i, ∫ x in S i, φ x := by
  have h1 : Pairwise (Function.onFun (AEDisjoint volume) S) := by
    intro i j hij
    have h2 : S i ∩ S j ⊆ frontier (S i) ∪ frontier (S j) := by
      rintro x ⟨hi, hj⟩
      by_contra hx
      simp only [mem_union, not_or, (hS _).isClosed.frontier_eq, mem_sdiff, not_and, not_not] at hx
      exact (hd hij).le_bot ⟨hx.1 hi, hx.2 hj⟩
    exact measure_mono_null h2 (measure_union_null ((hc i).addHaar_frontier volume)
      ((hc j).addHaar_frontier volume))
  rw [Measure.restrict_iUnion_ae h1 fun i => (hS i).measurableSet.nullMeasurableSet,
    Measure.sum_fintype]
  exact integral_finsetSum_measure fun i _ => hφ.continuousOn.integrableOn_compact (hS i)

end Simplex

/-! ## Theorem 7.4 -/

/-- **paper, Theorem 7.4.** For all `n, d, d', r` there is an `N` such that: let `A ⊆ ℝⁿ` be a
union of `k ≤ r` non-degenerate simplices (with vertices `V i 0, …, V i n`) with pairwise disjoint
interiors, let `h` have degree at most `d'` and `∫_A h ≠ 0`, and let `f ≠ 0` have degree at most `d`.
Then `∫_A f^m h ≠ 0` for some `m` with `1 ≤ m ≤ N`. -/
theorem polyfinite (n d d' r : ℕ) :
    ∃ N, ∀ (k : ℕ) (V : Fin k → Fin (n + 1) → (Fin n → ℝ)), k ≤ r →
      (∀ i, AffineIndependent ℝ (V i)) →
      Pairwise (Function.onFun Disjoint fun i => interior (convexHull ℝ (range (V i)))) →
      ∀ h f : MvPolynomial (Fin n) ℂ, h.totalDegree ≤ d' →
        ∫ x in ⋃ i, convexHull ℝ (range (V i)), evR h x ≠ 0 →
        f ≠ 0 → f.totalDegree ≤ d →
        ∃ m, 1 ≤ m ∧ m ≤ N ∧
          ∫ x in ⋃ i, convexHull ℝ (range (V i)), evR f x ^ m * evR h x ≠ 0 := by
  classical
  -- parameters: coefficients of `f`, of `h`, the vertices, and signs (zero for missing simplices)
  let σ := ((Fin n → Fin (d + 1)) ⊕ (Fin n → Fin (d' + 1))) ⊕ ((Fin r × Fin (n + 1) × Fin n) ⊕ Fin r)
  let W : (σ → ℂ) → Fin r → Fin (n + 1) → Fin n → ℂ := fun c i k j => c (.inr (.inl (i, k, j)))
  let Φ : ℕ → (σ → ℂ) → ℂ := fun m c => ∑ i : Fin r, c (.inr (.inr i)) *
    (Matrix.of fun l j : Fin n => W c i l.succ j - W c i 0 j).det *
    ∫ x in stdSimp n, evR (aeval (simpPoly (W c i)) (genBox n d fun e => c (.inl (.inl e))) ^ m *
      aeval (simpPoly (W c i)) (genBox n d' fun e => c (.inl (.inr e)))) x
  have hT : ∀ i j, IsPolyFam fun c : σ → ℂ => simpPoly (W c i) j := fun i j =>
    (IsPolyFam.C (IsPolyFn.coord _)).add (IsPolyFam.sum _ fun l =>
      (IsPolyFam.C ((IsPolyFn.coord _).sub (IsPolyFn.coord _))).mul (IsPolyFam.const _))
  have hΦ : ∀ m, IsPolyFn (Φ m) := fun m => IsPolyFn.sum _ fun i =>
    ((IsPolyFn.coord _).mul (IsPolyFn.det fun l j => (IsPolyFn.coord _).sub (IsPolyFn.coord _))).mul
      (IsPolyFam.integral (isCompact_stdSimp n)
        (((isPolyFam_genBox (fun e => IsPolyFn.coord _) (hT i)).pow m).mul
          (isPolyFam_genBox (fun e => IsPolyFn.coord _) (hT i))))
  obtain ⟨N, hN⟩ := exists_finite_determination Φ hΦ
  refine ⟨N, fun k V hk hV hdisj h f hh hh0 hf0 hf => ?_⟩
  by_contra! hcon
  obtain ⟨a, ha⟩ := exists_genBox hf
  obtain ⟨b, hb⟩ := exists_genBox hh
  let c : σ → ℂ := Sum.elim (Sum.elim a b) (Sum.elim
    (fun p => if hp : (p.1 : ℕ) < k then (V ⟨p.1, hp⟩ p.2.1 p.2.2 : ℂ) else 0)
    (fun i => if hp : (i : ℕ) < k then ((SignType.sign (edgeMat (V ⟨i, hp⟩)).det : ℝ) : ℂ) else 0))
  have key : ∀ m, Φ m c = ∫ x in ⋃ i, convexHull ℝ (range (V i)), evR f x ^ m * evR h x := by
    intro m
    rw [integral_iUnion_convex (fun i => (finite_range _).isCompact_convexHull ℝ)
      (fun i => convex_convexHull ℝ _) hdisj (φ := fun x => evR f x ^ m * evR h x) (((continuous_evR f).pow m).mul (continuous_evR h))]
    let g : ℕ → ℂ := fun i => if hp : i < k then
      ∫ x in convexHull ℝ (range (V ⟨i, hp⟩)), evR f x ^ m * evR h x else 0
    have h1 : ∀ i : Fin r, c (.inr (.inr i)) *
        (Matrix.of fun l j : Fin n => W c i l.succ j - W c i 0 j).det *
        ∫ x in stdSimp n, evR (aeval (simpPoly (W c i)) (genBox n d fun e => c (.inl (.inl e))) ^ m *
          aeval (simpPoly (W c i)) (genBox n d' fun e => c (.inl (.inr e)))) x = g i := by
      intro i
      by_cases hp : (i : ℕ) < k
      · have hW : W c i = fun k' j => (V ⟨i, hp⟩ k' j : ℂ) := by
          funext k' j; simp [W, c, hp]
        have e1 : c (.inr (.inr i)) = ((SignType.sign (edgeMat (V ⟨i, hp⟩)).det : ℝ) : ℂ) := by
          simp [c, hp]
        have e2 : (Matrix.of fun l j : Fin n => W c i l.succ j - W c i 0 j).det =
            ((edgeMat (V ⟨i, hp⟩)).det : ℂ) := by
          rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
          congr 1; ext l j; simp [hW, edgeMat]
        have e3 : genBox n d (fun e => c (.inl (.inl e))) = f := ha
        have e4 : genBox n d' (fun e => c (.inl (.inr e))) = h := hb
        simp only [g, dif_pos hp]
        rw [e1, e2, e3, e4, integral_simplex (hV _), hW, ← Complex.ofReal_mul, sign_mul_self]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only
        rw [← evR_simpPoly, ← evR_simpPoly]
        simp only [evR, map_mul, map_pow]
      · simp only [g, dif_neg hp]
        simp [c, hp]
    calc Φ m c = ∑ i : Fin r, g i := Finset.sum_congr rfl fun i _ => h1 i
      _ = ∑ i ∈ Finset.range r, g i := (Finset.sum_range g).symm
      _ = ∑ i ∈ Finset.range k, g i := (Finset.sum_subset (Finset.range_mono hk) fun i _ hi => by
          simp only [Finset.mem_range] at hi; simp only [g, dif_neg hi]).symm
      _ = _ := by
          rw [Finset.sum_range]
          exact Finset.sum_congr rfl fun i _ => by simp [g]
  have h2 := hN c fun m h1 h2 => by rw [key]; exact hcon m h1 h2
  obtain ⟨s, ψ, J, hinj, hint⟩ := polytope_pullback (fun i => Finset.univ.image (V i))
    (A := ⋃ i, convexHull ℝ (range (V i))) (by simp)
  have h3 := theorem_poly_i (n := fun _ : Fin s => n) (fun i => pull (ψ i) f)
    (fun i => pull (ψ i) h * J i) (fun i => (map_ne_zero_iff _ (hinj i)).2 hf0)
    ⟨1, fun m hm => by rw [← hint, ← key]; exact h2 m hm⟩ 0
  rw [← hint] at h3
  simp only [pow_zero, one_mul] at h3
  exact hh0 h3

/-! ## The lower bound for `N` -/

/-- The exponent vector in `n` variables of a monomial of degree `d` in `n + 1` variables. -/
def symExp {n d : ℕ} (z : Sym (Fin (n + 1)) d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (z : Multiset (Fin (n + 1))).count j.succ

theorem count_zero_add {n d : ℕ} (z : Sym (Fin (n + 1)) d) :
    (z : Multiset (Fin (n + 1))).count 0 + ∑ j, symExp z j = d := by
  have h1 : ∑ i, (z : Multiset (Fin (n + 1))).count i = d := by
    rw [Multiset.sum_count_eq_card fun a _ => Finset.mem_univ a]; exact z.2
  rw [Fin.sum_univ_succ] at h1
  simpa [symExp] using h1

theorem symExp_injective {n d : ℕ} : Function.Injective (symExp (n := n) (d := d)) := by
  intro z w h
  have h1 := count_zero_add z
  have h2 := count_zero_add w
  rw [h] at h1
  refine Sym.coe_injective (Multiset.ext.2 fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · omega
  · have := DFunLike.congr_fun h j
    simpa [symExp] using this

/-- `N` determines the polynomials of degree at most `d` on the cube. -/
def Determines (n d N : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → f.totalDegree ≤ d →
    ∃ m, 1 ≤ m ∧ m ≤ N ∧ ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m ≠ 0

theorem exists_determines (n d : ℕ) : ∃ N, Determines n d N := by
  classical
  obtain ⟨N, hN⟩ := proposition_finite n (Fintype.card (Fin n → Fin (d + 1))) 1
  refine ⟨N, fun f hf hd => hN f hf ?_⟩
  obtain ⟨a, rfl⟩ := exists_genBox hd
  refine (Finset.card_le_card (t := Finset.univ.image fun e : Fin n → Fin (d + 1) =>
    Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ)) fun s hs => ?_).trans Finset.card_image_le
  by_contra hcon
  refine mem_support_iff.1 hs ?_
  rw [genBox, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [coeff_monomial, ite_eq_right]
  rintro rfl
  exact hcon (Finset.mem_image_of_mem _ (Finset.mem_univ e))

/-- **The remark after Theorem 7.4.** `N ≥ (n+d choose n)` for the cube, `h = 1` and polynomials of
degree at most `d`. -/
theorem choose_le_of_determines {n d N : ℕ} (hN : Determines n d N) : (n + d).choose n ≤ N := by
  classical
  by_contra! hlt
  have hcard : Fintype.card (Sym (Fin (n + 1)) d) = (n + d).choose n := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    have : n + 1 + d - 1 = n + d := by omega
    rw [this, Nat.choose_symm_add]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let F : (Fin ((n + d).choose n) → ℂ) → MvPolynomial (Fin n) ℂ := fun c =>
    ∑ i, C (c i) * monomial (symExp (e i)) 1
  have hF : IsPolyFam F := IsPolyFam.sum _ fun i => (IsPolyFam.C (IsPolyFn.coord i)).mul
    (IsPolyFam.const _)
  have hP : ∀ m, IsPolyFn fun c => ∫ x in Icc (0 : Fin n → ℝ) 1, evR (F c ^ m) x := fun m =>
    (hF.pow m).integral isCompact_Icc
  choose P hP using hP
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_common_zero _ hlt (fun i : Fin N => P (i + 1)) fun i => by
    have : F 0 = 0 := by simp [F]
    rw [← hP]; beta_reduce; rw [this]; simp [evR]
  have hcoeff : ∀ i, AddMonoidAlgebra.coeff (F v) (symExp (e i)) = v i := by
    intro i
    simp only [F, C_mul_monomial, mul_one]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [coeff_monomial, ite_eq_left rfl]
    · intro j _ hj
      rw [coeff_monomial, ite_eq_right]
      exact fun h => hj (e.injective (symExp_injective h))
    · simp
  have hne : F v ≠ 0 := fun h => hv0 (funext fun i => by rw [← hcoeff, h]; simp)
  have hdeg : (F v).totalDegree ≤ d := by
    refine (totalDegree_finsetSum_le (d := d) fun i _ => ?_)
    rw [C_mul_monomial]
    refine (totalDegree_monomial_le _ _).trans ?_
    have := count_zero_add (e i)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [id]
    omega
  obtain ⟨m, hm1, hm2, hm⟩ := hN (F v) hne hdeg
  refine hm ?_
  have := hv ⟨m - 1, by omega⟩
  rw [← hP] at this
  simp only [Nat.sub_add_cancel hm1] at this
  simpa [evR] using this

/-- `N(n,d)`: the least `N` which determines the polynomials of degree at most `d` on the cube. -/
def leastN (n d : ℕ) : ℕ := sInf {N | Determines n d N}

theorem determines_leastN (n d : ℕ) : Determines n d (leastN n d) :=
  Nat.sInf_mem (exists_determines n d)

theorem choose_le_leastN (n d : ℕ) : (n + d).choose n ≤ leastN n d :=
  choose_le_of_determines (determines_leastN n d)

end SemialgMoments

end
