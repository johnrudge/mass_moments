module

public import SemialgMoments.Polytope
public import Problem26.KZPeriods
public import Mathlib.Basic.Sign.Basic

/-!
# Moments of polytopes with algebraic vertices are algebraic

Let `F` be a subfield of `ℝ`. If `A` is a finite union of polytopes with vertices in `Fⁿ` and
`p ∈ F[x]`, then `∫_A p ∈ F` (`polytope_integral_mem`). The proof integrates out one variable at a
time, in the class `PW` of piecewise polynomial functions, with pieces cut out by affine functionals
over `F`. `polytope_integral_mem_Qbar` is the case of algebraic numbers.
-/

open MeasureTheory MvPolynomial Problem26

@[expose] public section

namespace SemialgMoments

section Field

variable {F : Type*} [Field F] [Algebra F ℝ]

local notation "ι" => algebraMap F ℝ

theorem smul_eq_map_mul (c : F) (y : ℝ) : c • y = ι c * y := Algebra.smul_def c y

/-! ### Fourier–Motzkin elimination over `F` -/

theorem fourierMotzkinF {W E : Type*} [AddCommGroup W] [Module F W] (ev : W →ₗ[F] (E → ℝ)) (k : ℕ) :
    ∀ S : Finset (W × (Fin k → F)), ∃ T : Finset W, ∀ x,
      (∃ y : Fin k → ℝ, ∀ p ∈ S, 0 ≤ ev p.1 x + ∑ i, ι (p.2 i) * y i) ↔ ∀ g ∈ T, 0 ≤ ev g x := by
  classical
  induction k with
  | zero =>
    intro S
    refine ⟨S.image Prod.fst, fun x => ?_⟩
    simp
  | succ k ih =>
    intro S
    let S' : Finset (W × (Fin k → F)) :=
      (S.filter fun p => ι (p.2 0) = 0).image (fun p => (p.1, Fin.tail p.2)) ∪
      ((S ×ˢ S).filter fun p => 0 < ι (p.1.2 0) ∧ ι (p.2.2 0) < 0).image
        (fun p => (p.1.2 0 • p.2.1 - p.2.2 0 • p.1.1,
          p.1.2 0 • Fin.tail p.2.2 - p.2.2 0 • Fin.tail p.1.2))
    obtain ⟨T, hT⟩ := ih S'
    refine ⟨T, fun x => ?_⟩
    rw [← hT x]
    have e1 : (∃ y : Fin (k + 1) → ℝ, ∀ p ∈ S, 0 ≤ ev p.1 x + ∑ i, ι (p.2 i) * y i) ↔
        ∃ y : Fin k → ℝ, ∃ t : ℝ, ∀ p ∈ S,
          0 ≤ (ev p.1 x + ∑ i, ι (Fin.tail p.2 i) * y i) + ι (p.2 0) * t := by
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨Fin.tail y, y 0, fun p hp => ?_⟩
        have := hy p hp
        rw [Fin.sum_univ_succ] at this
        simp only [Fin.tail]
        linarith
      · rintro ⟨y, t, hy⟩
        refine ⟨Fin.cons t y, fun p hp => ?_⟩
        have := hy p hp
        rw [Fin.sum_univ_succ]
        simp only [Fin.tail, Fin.cons_zero, Fin.cons_succ] at this ⊢
        linarith
    rw [e1]
    refine exists_congr fun y => ?_
    rw [fourierMotzkin_one S (fun p => ev p.1 x + ∑ i, ι (Fin.tail p.2 i) * y i)
      (fun p => ι (p.2 0))]
    have hcomb : ∀ p q : W × (Fin (k + 1) → F),
        ev (p.2 0 • q.1 - q.2 0 • p.1) x +
          ∑ i, ι ((p.2 0 • Fin.tail q.2 - q.2 0 • Fin.tail p.2) i) * y i =
        ι (p.2 0) * (ev q.1 x + ∑ i, ι (Fin.tail q.2 i) * y i) -
          ι (q.2 0) * (ev p.1 x + ∑ i, ι (Fin.tail p.2 i) * y i) := by
      intro p q
      simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, map_mul,
        smul_eq_map_mul, Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
      ring
    constructor
    · rintro ⟨h0, h1⟩ p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.mem_filter] at hq
        exact h0 q hq.1 hq.2
      · obtain ⟨⟨q, q'⟩, hq, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.mem_filter, Finset.mem_product] at hq
        have := h1 q hq.1.1 q' hq.1.2 hq.2.1 hq.2.2
        simp only [hcomb]
        exact this
    · intro h
      refine ⟨fun p hp h0 => ?_, fun p hp q hq h1 h2 => ?_⟩
      · exact h (p.1, Fin.tail p.2) (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨p, Finset.mem_filter.2 ⟨hp, h0⟩, rfl⟩))
      · have := h _ (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, h1, h2⟩, rfl⟩))
        simp only [hcomb] at this
        exact this

/-- The affine functional `x ↦ p₀ + Σ pᵢ xᵢ` with coefficients in `F`. -/
noncomputable def affF {n : ℕ} : (F × (Fin n → F)) →ₗ[F] ((Fin n → ℝ) → ℝ) where
  toFun p x := ι p.1 + ∑ i, ι (p.2 i) * x i
  map_add' p q := by
    ext x; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      map_add]
    ring
  map_smul' c p := by
    ext x; simp [mul_add, Finset.mul_sum, mul_assoc, Algebra.smul_def]

theorem affF_apply {n : ℕ} (p : F × (Fin n → F)) (x : Fin n → ℝ) :
    affF p x = ι p.1 + ∑ i, ι (p.2 i) * x i := rfl

theorem sum_single_mulF {n : ℕ} (i : Fin n) (c : F) (x : Fin n → ℝ) :
    ∑ j, ι ((Pi.single i c : Fin n → F) j) * x j = ι c * x i := by
  rw [Finset.sum_eq_single i] <;> simp +contextual

/-- The convex hull of finitely many points of `Fⁿ` is given by affine inequalities over `F`. -/
theorem convexHull_eq_ineqsF {n : ℕ} (V : Finset (Fin n → ℝ))
    (hV : ∀ v ∈ V, ∀ j, ∃ c : F, ι c = v j) :
    ∃ T : Finset (F × (Fin n → F)),
      convexHull ℝ (V : Set (Fin n → ℝ)) = {x | ∀ g ∈ T, 0 ≤ affF g x} := by
  classical
  let e := V.equivFin
  choose w' hw' using fun i : Fin V.card => hV _ (e.symm i).2
  let v : Fin V.card → (Fin n → ℝ) := fun i => (e.symm i : Fin n → ℝ)
  have hv : ∀ i j, ι (w' i j) = v i j := hw'
  let S : Finset ((F × (Fin n → F)) × (Fin V.card → F)) :=
    Finset.univ.image (fun i : Fin V.card => ((0 : F × (Fin n → F)), Pi.single i (1 : F))) ∪
    {(((1 : F), 0), fun _ => -1), (((-1 : F), 0), fun _ => 1)} ∪
    (Finset.univ.image (fun j : Fin n => (((0 : F), Pi.single j (1 : F)), fun i => -w' i j)) ∪
    Finset.univ.image (fun j : Fin n => (((0 : F), Pi.single j (-1 : F)), fun i => w' i j)))
  obtain ⟨T, hT⟩ := fourierMotzkinF (affF (n := n)) V.card S
  refine ⟨T, ?_⟩
  have hS : ∀ x (y : Fin V.card → ℝ), (∀ p ∈ S, 0 ≤ affF p.1 x + ∑ i, ι (p.2 i) * y i) ↔
      (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∑ i, y i • v i = x := by
    intro x y
    have h1 : (∑ i, y i • v i = x) ↔ ∀ j, ∑ i, v i j * y i = x j := by
      rw [funext_iff]
      refine forall_congr' fun j => ?_
      simp [Finset.sum_apply, mul_comm]
    rw [h1]
    simp only [S, Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_univ,
      forall_true_left, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      affF_apply, sum_single_mulF, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, map_zero,
      map_one, map_neg, hv,
      Finset.sum_const_zero, neg_mul, one_mul, Finset.sum_neg_distrib, zero_add, add_zero]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      refine ⟨fun i => @h1 i, by linarith, fun j => ?_⟩
      have := @h4 j
      have := @h5 j
      linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, by linarith, by linarith⟩, fun {j} => ?_, fun {j} => ?_⟩ <;>
      · have := h3 j
        linarith
  ext x
  rw [Set.mem_ofPred_eq, ← hT x]
  simp only [hS]
  constructor
  · intro hx
    obtain ⟨w, hw0, hw1, hw2⟩ := Finset.mem_convexHull'.1 hx
    refine ⟨fun i => w (v i), fun i => hw0 _ (e.symm i).2, ?_, ?_⟩
    · rw [← hw1, ← Finset.sum_coe_sort V]
      exact Equiv.sum_comp e.symm (fun z : V => w z)
    · rw [← hw2, ← Finset.sum_coe_sort V]
      exact Equiv.sum_comp e.symm (fun z : V => w z • (z : Fin n → ℝ))
  · rintro ⟨y, h0, h1, h2⟩
    exact mem_convexHull_of_exists_fintype y v h0 h1 (fun i => (e.symm i).2) h2

/-! ### Integrals of polynomials between polynomial bounds -/

/-- An affine functional as a polynomial. -/
noncomputable def affPoly {n : ℕ} (g : F × (Fin n → F)) : MvPolynomial (Fin n) F :=
  C g.1 + ∑ i, C (g.2 i) * X i

theorem aeval_affPoly {n : ℕ} (g : F × (Fin n → F)) (x : Fin n → ℝ) :
    aeval x (affPoly g) = affF g x := by
  simp [affPoly, affF_apply, map_sum]

theorem continuous_aeval_cons {n : ℕ} (q : MvPolynomial (Fin (n + 1)) F) (x : Fin n → ℝ) :
    Continuous fun t : ℝ => aeval (Fin.cons t x : Fin (n + 1) → ℝ) q := by
  have h : ∀ y : Fin (n + 1) → ℝ, aeval y q = eval y (map ι q) := fun y => by
    rw [eval_map]; rfl
  simp only [h]
  refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using continuous_id'
  · simpa using continuous_const

theorem exists_integral_poly {n : ℕ} (a b : MvPolynomial (Fin n) F)
    (q : MvPolynomial (Fin (n + 1)) F) : ∃ q' : MvPolynomial (Fin n) F, ∀ x : Fin n → ℝ,
      ∫ t in (aeval x a)..(aeval x b), aeval (Fin.cons t x : Fin (n + 1) → ℝ) q = aeval x q' := by
  induction q using MvPolynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    obtain ⟨q₁', h₁⟩ := h₁
    obtain ⟨q₂', h₂⟩ := h₂
    refine ⟨q₁' + q₂', fun x => ?_⟩
    simp only [map_add]
    rw [intervalIntegral.integral_add ((continuous_aeval_cons _ _).intervalIntegrable _ _)
      ((continuous_aeval_cons _ _).intervalIntegrable _ _), h₁, h₂]
  | monomial s c =>
    refine ⟨C (c * ((s 0 + 1 : ℕ) : F)⁻¹) * (∏ i : Fin n, X i ^ s i.succ) *
      (b ^ (s 0 + 1) - a ^ (s 0 + 1)), fun x => ?_⟩
    have h1 : ∀ t : ℝ, aeval (Fin.cons t x : Fin (n + 1) → ℝ) (monomial s c) =
        (ι c * ∏ i : Fin n, x i ^ s i.succ) * t ^ s 0 := fun t => by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [map_mul, map_sub, map_pow, map_prod, aeval_C, aeval_X, map_inv₀, map_natCast]
    push_cast
    ring

/-! ### Piecewise polynomial functions -/

/-- The points `x`, `x₀` are on the same side of all the hyperplanes in `G`. -/
def SameSign {n : ℕ} (G : Finset (F × (Fin n → F))) (x x₀ : Fin n → ℝ) : Prop :=
  ∀ g ∈ G, SignType.sign (affF g x) = SignType.sign (affF g x₀)

variable (F) in
/-- `φ` is polynomial over `F` on each cell of an arrangement of hyperplanes over `F`. -/
def PW {n : ℕ} (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ G : Finset (F × (Fin n → F)), ∀ x₀, ∃ q : MvPolynomial (Fin n) F, ∀ x, SameSign G x x₀ →
    φ x = aeval x q

open Classical in
/-- A polynomial cut off to a cell. -/
noncomputable def piece {n : ℕ} (G : Finset (F × (Fin n → F))) (σ : F × (Fin n → F) → SignType)
    (q : MvPolynomial (Fin n) F) (x : Fin n → ℝ) : ℝ :=
  if ∀ g ∈ G, SignType.sign (affF g x) = σ g then aeval x q else 0

theorem PW.decomp {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (h : PW F φ) :
    ∃ (G : Finset (F × (Fin n → F))) (κ : Type) (_ : Fintype κ)
      (σ : κ → F × (Fin n → F) → SignType) (q : κ → MvPolynomial (Fin n) F),
      ∀ x, φ x = ∑ k, piece G (σ k) (q k) x := by
  classical
  obtain ⟨G, hG⟩ := h
  let e := G.equivFin
  let σ : (Fin G.card → SignType) → F × (Fin n → F) → SignType := fun k g =>
    if hg : g ∈ G then k (e ⟨g, hg⟩) else 0
  have hq : ∀ k : Fin G.card → SignType, ∃ q : MvPolynomial (Fin n) F, ∀ x,
      (∀ g ∈ G, SignType.sign (affF g x) = σ k g) → φ x = aeval x q := by
    intro k
    by_cases h : ∃ x₀, ∀ g ∈ G, SignType.sign (affF g x₀) = σ k g
    · obtain ⟨x₀, h₀⟩ := h
      obtain ⟨q, hq⟩ := hG x₀
      exact ⟨q, fun x hx => hq x fun g hg => (hx g hg).trans (h₀ g hg).symm⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩
  choose q hq using hq
  refine ⟨G, Fin G.card → SignType, inferInstance, σ, q, fun x => ?_⟩
  let k₀ : Fin G.card → SignType := fun i => SignType.sign (affF (e.symm i : F × (Fin n → F)) x)
  have hk₀ : ∀ g ∈ G, SignType.sign (affF g x) = σ k₀ g := fun g hg => by
    simp only [σ, k₀, dite_eq_left hg, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single k₀]
  · rw [piece, ite_eq_left hk₀]; exact hq k₀ x hk₀
  · intro k _ hk
    rw [piece, ite_eq_right]
    intro hk'
    refine hk (funext fun i => ?_)
    have h1 := hk' _ (e.symm i).2
    simp only [σ, dite_eq_left (e.symm i).2, Subtype.coe_eta, Equiv.apply_symm_apply] at h1
    exact h1.symm
  · simp

theorem continuous_affF {n : ℕ} (g : F × (Fin n → F)) : Continuous (affF g) := by
  change Continuous fun x : Fin n → ℝ => ι g.1 + ∑ i, ι (g.2 i) * x i
  fun_prop

theorem continuous_aevalF {n : ℕ} (q : MvPolynomial (Fin n) F) :
    Continuous fun x : Fin n → ℝ => aeval x q := by
  have h : ∀ y : Fin n → ℝ, aeval y q = eval y (map ι q) := fun y => by rw [eval_map]; rfl
  simp only [h]
  exact MvPolynomial.continuous_eval _

theorem measurable_piece {n : ℕ} (G : Finset (F × (Fin n → F))) (σ : F × (Fin n → F) → SignType)
    (q : MvPolynomial (Fin n) F) : Measurable (piece G σ q) := by
  classical
  refine Measurable.ite ?_ (continuous_aevalF q).measurable measurable_const
  have : {x : Fin n → ℝ | ∀ g ∈ G, SignType.sign (affF g x) = σ g} =
      ⋂ g ∈ G, {x | SignType.sign (affF g x) = σ g} := by ext; simp
  rw [this]
  refine G.measurableSet_biInter fun g _ => ?_
  have hm := (continuous_affF g).measurable
  rcases h : σ g with _ | _ | _
  · simp only [SignType.zero_eq_zero, sign_eq_zero_iff]
    exact hm (measurableSet_singleton 0)
  · simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
    exact hm measurableSet_Iio
  · simp only [SignType.pos_eq_one, sign_eq_one_iff]
    exact hm measurableSet_Ioi

theorem integrableOn_piece {n : ℕ} (G : Finset (F × (Fin n → F)))
    (σ : F × (Fin n → F) → SignType) (q : MvPolynomial (Fin n) F) (a b : ℝ) :
    IntegrableOn (fun x => ((piece G σ q x : ℝ) : ℂ)) (OBox n a b) := by
  classical
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := fun _ : Fin n => a)
    (b := fun _ => b)).exists_bound_of_continuousOn (continuous_aevalF q).continuousOn
  refine integrableOn_of_bdd (C := |B|) (Complex.measurable_ofReal.comp (measurable_piece G σ q))
    fun x hx => ?_
  rw [Complex.norm_real, piece]
  split_ifs
  · exact (hB x (OBox_subset_Icc _ _ _ hx)).trans (le_abs_self _)
  · rw [norm_zero]; exact abs_nonneg _

/-! ### Integrating out one variable -/

theorem affF_cons {n : ℕ} (p : F × (Fin (n + 1) → F)) (t : ℝ) (x : Fin n → ℝ) :
    affF p (Fin.cons t x) = affF (p.1, Fin.tail p.2) x + ι (p.2 0) * t := by
  simp only [affF_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  ring

/-- Solving a sign condition for the last variable. -/
theorem sign_iff {c d t : ℝ} {s : SignType} (hc : c ≠ 0) (hs : s ≠ 0) :
    SignType.sign (d + c * t) = s ↔
      if s = SignType.sign c then -c⁻¹ * d < t else t < -c⁻¹ * d := by
  have e : d + c * t = c * (t - -c⁻¹ * d) := by field_simp; ring
  rw [e, sign_mul]
  rcases lt_or_gt_of_ne hc with h | h
  · rw [sign_neg h]
    rcases s with _ | _ | _
    · exact absurd rfl hs
    · simp only [SignType.neg_eq_neg_one, neg_mul, one_mul, neg_inj, sign_eq_one_iff, ite_true]
      constructor <;> intro h <;> linarith
    · simp [SignType.pos_eq_one, neg_eq_iff_eq_neg, sign_eq_neg_one_iff]
      constructor <;> intro h <;> linarith
  · rw [sign_pos h]
    rcases s with _ | _ | _
    · exact absurd rfl hs
    · simp [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
      constructor <;> intro h <;> linarith
    · simp [SignType.pos_eq_one, sign_eq_one_iff]
      constructor <;> intro h <;> linarith

theorem sign_eq_pos {y z : ℝ} (h : SignType.sign y = SignType.sign z) : 0 < y ↔ 0 < z := by
  rw [← sign_eq_one_iff, h, sign_eq_one_iff]

theorem sign_eq_nonneg {y z : ℝ} (h : SignType.sign y = SignType.sign z) : 0 ≤ y ↔ 0 ≤ z := by
  rw [← sign_nonneg_iff, h, sign_nonneg_iff]

theorem PW_integral_piece {n : ℕ} (R : F) (G : Finset (F × (Fin (n + 1) → F)))
    (σ : F × (Fin (n + 1) → F) → SignType) (q : MvPolynomial (Fin (n + 1)) F) :
    PW F fun x : Fin n → ℝ => ∫ t in Set.Ioo (-ι R) (ι R), piece G σ q (Fin.cons t x) := by
  classical
  let tl : F × (Fin (n + 1) → F) → F × (Fin n → F) := fun g => (g.1, Fin.tail g.2)
  have htl : ∀ g t x, affF g (Fin.cons t x) = affF (tl g) x + ι (g.2 0) * t := affF_cons
  by_cases hA : ∃ g ∈ G, ι (g.2 0) ≠ 0 ∧ σ g = 0
  · obtain ⟨g, hg, hg0, hσ⟩ := hA
    refine ⟨∅, fun _ => ⟨0, fun x _ => ?_⟩⟩
    rw [map_zero]
    refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
    have : ∀ᵐ t : ℝ, t ≠ -(ι (g.2 0))⁻¹ * affF (tl g) x := by simp [ae_iff]
    filter_upwards [this] with t ht
    rw [piece, ite_eq_right]; · rfl
    intro h
    have h1 := h g hg
    rw [hσ, sign_eq_zero_iff, htl] at h1
    refine ht ?_
    field_simp
    linarith
  push Not at hA
  let root : F × (Fin (n + 1) → F) → F × (Fin n → F) := fun g => (-(g.2 0)⁻¹) • tl g
  have hroot : ∀ g x, affF (root g) x = -(ι (g.2 0))⁻¹ * affF (tl g) x := fun g x => by
    simp only [root, map_smul, Pi.smul_apply, smul_eq_map_mul, map_neg, map_inv₀]
  let Lw : Finset (F × (Fin n → F)) := insert (-R, 0)
    ((G.filter fun g => ι (g.2 0) ≠ 0 ∧ σ g = SignType.sign (ι (g.2 0))).image root)
  let Up : Finset (F × (Fin n → F)) := insert (R, 0)
    ((G.filter fun g => ι (g.2 0) ≠ 0 ∧ σ g ≠ SignType.sign (ι (g.2 0))).image root)
  let G' : Finset (F × (Fin n → F)) :=
    G.image tl ∪ ((Lw ∪ Up) ×ˢ (Lw ∪ Up)).image fun p => p.1 - p.2
  have hcst : ∀ (c : F) (x : Fin n → ℝ), affF (c, 0) x = ι c := fun c x => by simp [affF_apply]
  -- the domain of integration
  have hdom : ∀ x t, (t ∈ Set.Ioo (-ι R) (ι R) ∧
      ∀ g ∈ G, SignType.sign (affF g (Fin.cons t x)) = σ g) ↔
      (∀ l ∈ Lw, affF l x < t) ∧ (∀ u ∈ Up, t < affF u x) ∧
        ∀ g ∈ G, ι (g.2 0) = 0 → SignType.sign (affF (tl g) x) = σ g := by
    intro x t
    simp only [Lw, Up, Finset.forall_mem_insert, Finset.forall_mem_image, Finset.mem_filter,
      hcst, map_neg, hroot, htl]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, fun {g} hg => ?_⟩, ⟨h2, fun {g} hg => ?_⟩, fun g hg hg0 => ?_⟩
      · have := (sign_iff hg.2.1 (hA g hg.1 hg.2.1)).1 (h3 g hg.1)
        rwa [ite_eq_left hg.2.2] at this
      · have := (sign_iff hg.2.1 (hA g hg.1 hg.2.1)).1 (h3 g hg.1)
        rwa [ite_eq_right hg.2.2] at this
      · have := h3 g hg
        rwa [hg0, zero_mul, add_zero] at this
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      refine ⟨⟨h1, h3⟩, fun g hg => ?_⟩
      by_cases hg0 : ι (g.2 0) = 0
      · rw [hg0, zero_mul, add_zero]; exact h5 g hg hg0
      · refine (sign_iff hg0 (hA g hg hg0)).2 ?_
        split_ifs with h
        · exact h2 ⟨hg, hg0, h⟩
        · exact h4 ⟨hg, hg0, h⟩
  have hint : ∀ (x : Fin n → ℝ) (S : Set ℝ), MeasurableSet S →
      (∀ t, (t ∈ Set.Ioo (-ι R) (ι R) ∧
        ∀ g ∈ G, SignType.sign (affF g (Fin.cons t x)) = σ g) ↔ t ∈ S) →
      ∫ t in Set.Ioo (-ι R) (ι R), piece G σ q (Fin.cons t x) =
        ∫ t in S, aeval (Fin.cons t x : Fin (n + 1) → ℝ) q := by
    intro x S hS h
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator hS]
    congr 1
    ext t
    by_cases ht : t ∈ S
    · have h1 := (h t).2 ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem h1.1, piece, ite_eq_left h1.2]
    · rw [Set.indicator_of_notMem ht]
      by_cases ht' : t ∈ Set.Ioo (-ι R) (ι R)
      · rw [Set.indicator_of_mem ht', piece, ite_eq_right fun h2 => ht ((h t).1 ⟨ht', h2⟩)]
      · rw [Set.indicator_of_notMem ht']
  refine ⟨G', fun x₀ => ?_⟩
  obtain ⟨l, hl, hlmax⟩ := Lw.exists_max_image (fun g => affF g x₀) ⟨_, Finset.mem_insert_self _ _⟩
  obtain ⟨u, hu, humin⟩ := Up.exists_min_image (fun g => affF g x₀) ⟨_, Finset.mem_insert_self _ _⟩
  have hdiff : ∀ x, SameSign G' x x₀ → ∀ a ∈ Lw ∪ Up, ∀ b ∈ Lw ∪ Up,
      SignType.sign (affF a x - affF b x) = SignType.sign (affF a x₀ - affF b x₀) := by
    intro x hx a ha b hb
    have := hx (a - b) (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩))
    simpa only [map_sub, Pi.sub_apply] using this
  have hl' := Finset.mem_union_left Up hl
  have hu' := Finset.mem_union_right Lw hu
  have hlx : ∀ x, SameSign G' x x₀ → ∀ l' ∈ Lw, affF l' x ≤ affF l x := fun x hx l' h' => by
    rw [← sub_nonneg, sign_eq_nonneg (hdiff x hx l hl' l' (Finset.mem_union_left _ h')), sub_nonneg]
    exact hlmax l' h'
  have hux : ∀ x, SameSign G' x x₀ → ∀ u' ∈ Up, affF u x ≤ affF u' x := fun x hx u' h' => by
    rw [← sub_nonneg, sign_eq_nonneg (hdiff x hx u' (Finset.mem_union_right _ h') u hu'), sub_nonneg]
    exact humin u' h'
  by_cases hP : affF l x₀ < affF u x₀ ∧
      ∀ g ∈ G, ι (g.2 0) = 0 → SignType.sign (affF (tl g) x₀) = σ g
  · obtain ⟨q', hq'⟩ := exists_integral_poly (affPoly l) (affPoly u) q
    refine ⟨q', fun x hx => ?_⟩
    have hlt : affF l x < affF u x := by
      rw [← sub_pos, sign_eq_pos (hdiff x hx u hu' l hl'), sub_pos]; exact hP.1
    rw [← hq', aeval_affPoly, aeval_affPoly, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo]
    refine hint x _ measurableSet_Ioo fun t => (hdom x t).trans ⟨fun h => ⟨h.1 l hl, h.2.1 u hu⟩,
      fun h => ⟨fun l' h' => (hlx x hx l' h').trans_lt h.1,
        fun u' h' => h.2.trans_le (hux x hx u' h'), fun g hg hg0 => ?_⟩⟩
    rw [hx (tl g) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))]
    exact hP.2 g hg hg0
  · refine ⟨0, fun x hx => ?_⟩
    rw [map_zero]
    change (∫ t in Set.Ioo (-ι R) (ι R), piece G σ q (Fin.cons t x)) = 0
    rw [hint x ∅ MeasurableSet.empty fun t => (hdom x t).trans ⟨fun h => ?_, fun h => h.elim⟩,
      Measure.restrict_empty, integral_zero_measure]
    refine hP ⟨?_, fun g hg hg0 => ?_⟩
    · rw [← sub_pos, ← sign_eq_pos (hdiff x hx u hu' l hl'), sub_pos]
      exact (h.1 l hl).trans (h.2.1 u hu)
    · rw [← hx (tl g) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))]
      exact h.2.2 g hg hg0

/-- The integral of a piecewise polynomial function over `F` on a box lies in `F`. -/
theorem PW_integral_mem (R : F) : ∀ (n : ℕ) (φ : (Fin n → ℝ) → ℝ), PW F φ →
    ∃ c : F, ∫ x in OBox n (-ι R) (ι R), φ x = ι c := by
  intro n
  induction n with
  | zero =>
    intro φ hφ
    obtain ⟨G, hG⟩ := hφ
    obtain ⟨q, hq⟩ := hG 0
    refine ⟨q.aeval (fun i => i.elim0), ?_⟩
    have h1 : OBox 0 (-ι R) (ι R) = Set.univ := Set.eq_univ_of_forall fun x => mem_OBox.2 fun i => i.elim0
    have h2 : ∀ x : Fin 0 → ℝ, φ x = ι (q.aeval fun i => i.elim0) := fun x => by
      obtain rfl := Subsingleton.elim x 0
      rw [hq 0 fun g _ => rfl, ← MvPolynomial.aeval_algebraMap_apply]
      congr 2
      ext i; exact i.elim0
    rw [h1, Measure.restrict_univ]
    simp only [h2]
    rw [integral_const, Measure.real, volume_pi, Measure.pi_of_empty]
    simp
  | succ n ih =>
    intro φ hφ
    obtain ⟨G, κ, _, σ, q, h⟩ := hφ.decomp
    have hpc : ∀ k, ∃ c : F, ∫ x in OBox (n + 1) (-ι R) (ι R), piece G (σ k) (q k) x = ι c := by
      intro k
      obtain ⟨c, hc⟩ := ih _ (PW_integral_piece R G (σ k) (q k))
      refine ⟨c, ?_⟩
      have h1 := setIntegral_OBox_succ (integrableOn_piece G (σ k) (q k) (-ι R) (ι R))
      simp only [integral_complex_ofReal] at h1
      rw [← hc]
      exact_mod_cast h1
    choose c hc using hpc
    refine ⟨∑ k, c k, ?_⟩
    simp only [h]
    rw [integral_finsetSum, map_sum]
    · exact Finset.sum_congr rfl fun k _ => hc k
    · intro k _
      have := (integrableOn_piece G (σ k) (q k) (-ι R) (ι R)).re
      simpa [IntegrableOn] using this

/-- If the vertices of finitely many polytopes and the coefficients of `p` lie in `F ⊆ ℝ`, then so
does the integral of `p` over the union of the polytopes. -/
theorem polytope_integral_mem {n k : ℕ} (V : Fin k → Finset (Fin n → ℝ))
    (hV : ∀ i, ∀ v ∈ V i, ∀ j, ∃ c : F, ι c = v j) {A : Set (Fin n → ℝ)}
    (hA : A = ⋃ i, convexHull ℝ (V i : Set (Fin n → ℝ))) (p : MvPolynomial (Fin n) F) :
    ∃ c : F, ∫ x in A, aeval x p = ι c := by
  classical
  choose T hT using fun i => convexHull_eq_ineqsF (V i) (hV i)
  have hcomp : IsCompact A := by
    rw [hA]; exact isCompact_iUnion fun i => (V i).finite_toSet.isCompact_convexHull ℝ
  obtain ⟨B, hB⟩ := hcomp.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_gt (max B 0)
  have hsub : A ⊆ OBox n (-ι (R : F)) (ι (R : F)) := fun x hx => mem_OBox.2 fun i => by
    have h1 := (norm_le_pi_norm x i).trans (hB x hx)
    rw [map_natCast]
    exact abs_lt.1 (h1.trans_lt ((le_max_left _ _).trans_lt hR))
  have hmem : ∀ x, x ∈ A ↔ ∃ i, ∀ g ∈ T i, 0 ≤ affF g x := fun x => by
    rw [hA, Set.mem_iUnion]
    refine exists_congr fun i => ?_
    rw [hT]; rfl
  obtain ⟨c, hc⟩ := PW_integral_mem (R : F) n (A.indicator fun x => aeval x p)
    ⟨Finset.univ.biUnion T, fun x₀ => by
      have key : ∀ x, SameSign (Finset.univ.biUnion T) x x₀ → (x ∈ A ↔ x₀ ∈ A) := fun x hx => by
        rw [hmem, hmem]
        refine exists_congr fun i => forall₂_congr fun g hg => ?_
        exact sign_eq_nonneg (hx g (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hg⟩))
      by_cases h : x₀ ∈ A
      · exact ⟨p, fun x hx => Set.indicator_of_mem ((key x hx).2 h) _⟩
      · exact ⟨0, fun x hx => by
          rw [Set.indicator_of_notMem fun h' => h ((key x hx).1 h'), map_zero]⟩⟩
  refine ⟨c, ?_⟩
  rw [← hc, setIntegral_indicator hcomp.measurableSet, Set.inter_eq_self_of_subset_right hsub]

end Field

/-- The integral over a finite union of polytopes with algebraic vertices of a polynomial with
algebraic coefficients is algebraic. -/
theorem polytope_integral_mem_Qbar {n k : ℕ} (V : Fin k → Finset (Fin n → ℝ))
    (hV : ∀ i, ∀ v ∈ V i, ∀ j, IsAlgebraic ℚ (v j)) {A : Set (Fin n → ℝ)}
    (hA : A = ⋃ i, convexHull ℝ (V i : Set (Fin n → ℝ))) (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ s, AddMonoidAlgebra.coeff p s ∈ KZ.Qbar) : ∫ x in A, evR p x ∈ KZ.Qbar := by
  have hcomp : IsCompact A := by
    rw [hA]; exact isCompact_iUnion fun i => (V i).finite_toSet.isCompact_convexHull ℝ
  have h1 : ∀ x, evR p x = ∑ s ∈ p.support, AddMonoidAlgebra.coeff p s *
      ((aeval x (monomial s (1 : KZ.RealAlg)) : ℝ) : ℂ) := fun x => by
    rw [evR, eval_eq]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [aeval_monomial, Finsupp.prod]
    simp
  simp only [h1]
  have h2 : ∀ s, IntegrableOn (fun x : Fin n → ℝ => AddMonoidAlgebra.coeff p s *
      ((aeval x (monomial s (1 : KZ.RealAlg)) : ℝ) : ℂ)) A := fun s =>
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_aevalF _))).continuousOn.integrableOn_compact hcomp
  rw [integral_finsetSum _ fun s _ => h2 s]
  refine sum_mem fun s _ => ?_
  rw [integral_const_mul]
  refine mul_mem (hp s) ?_
  obtain ⟨c, hc⟩ := polytope_integral_mem (F := KZ.RealAlg) V (fun i v hv j =>
    ⟨⟨v j, mem_algebraicClosure_iff.2 (hV i v hv j)⟩, rfl⟩) hA (monomial s 1)
  rw [integral_complex_ofReal, hc]
  exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algebraMap (A := ℂ))

end SemialgMoments

end
