module

public import SemialgMoments.PolyDefs
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Tactic

/-!
# Polytopes: reduction of integrals over finite unions of polytopes to cubes

(Paper, `cor:polytope` and `cor:zhao`.)
Instead of a triangulation we use a cell decomposition adapted to finitely many affine functionals.
-/

open MeasureTheory MvPolynomial

@[expose] public section

namespace SemialgMoments

/-! ### Trusted definitions -/

/-- `A` is a non-empty finite union of bounded `n`-dimensional polytopes in `ℝⁿ`: convex hulls of
finite sets of points (with arbitrary real coordinates), each with non-empty interior. -/
def IsPolytopeUnion {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  A.Nonempty ∧ ∃ (k : ℕ) (V : Fin k → Finset (Fin n → ℝ)),
    (∀ i, (interior (convexHull ℝ (V i : Set (Fin n → ℝ)))).Nonempty) ∧
    A = ⋃ i, convexHull ℝ (V i : Set (Fin n → ℝ))

/-- A Mathieu subspace of `ℂ[x₁,…,xₙ]`: if all `f^m`, `m ≥ 1`, are in `V` then for every `g`
all but finitely many of the `g f^m` are in `V`. -/
def IsMathieuSubspace {n : ℕ} (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ f, (∀ m ≥ 1, f ^ m ∈ V) → ∀ g, ∃ m₀, ∀ m ≥ m₀, g * f ^ m ∈ V

/-! ### Fourier–Motzkin elimination -/

section FM

variable {W E : Type*} [AddCommGroup W] [Module ℝ W]

theorem fourierMotzkin_one {ι : Type*} (S : Finset ι) (q c : ι → ℝ) :
    (∃ t : ℝ, ∀ i ∈ S, 0 ≤ q i + c i * t) ↔
      (∀ i ∈ S, c i = 0 → 0 ≤ q i) ∧
        ∀ i ∈ S, ∀ j ∈ S, 0 < c i → c j < 0 → 0 ≤ c i * q j - c j * q i := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun i hi h0 => by simpa [h0] using ht i hi, fun i hi j hj h1 h2 => ?_⟩
    have a := mul_nonneg h1.le (ht j hj)
    have b := mul_nonneg (neg_pos.2 h2).le (ht i hi)
    nlinarith
  · rintro ⟨h0, h1⟩
    have key : ∃ t : ℝ, (∀ i ∈ S.filter (fun i => 0 < c i), -q i / c i ≤ t) ∧
        ∀ j ∈ S.filter (fun i => c i < 0), t ≤ -q j / c j := by
      have hle : ∀ i ∈ S.filter (fun i => 0 < c i), ∀ j ∈ S.filter (fun i => c i < 0),
          -q i / c i ≤ -q j / c j := by
        intro i hi j hj
        rw [Finset.mem_filter] at hi hj
        have := h1 i hi.1 j hj.1 hi.2 hj.2
        rw [← neg_div_neg_eq (-q j), div_le_div_iff₀ hi.2 (neg_pos.2 hj.2)]
        nlinarith
      by_cases hne : (S.filter (fun i => 0 < c i)).Nonempty
      · refine ⟨(S.filter (fun i => 0 < c i)).sup' hne fun i => -q i / c i,
          fun i hi => Finset.le_sup' (fun i => -q i / c i) hi, fun j hj => ?_⟩
        exact Finset.sup'_le _ _ fun i hi => hle i hi j hj
      · by_cases hne' : (S.filter (fun i => c i < 0)).Nonempty
        · refine ⟨(S.filter (fun i => c i < 0)).inf' hne' fun i => -q i / c i, fun i hi => ?_,
            fun i hi => Finset.inf'_le (fun i => -q i / c i) hi⟩
          exact absurd ⟨i, hi⟩ hne
        · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hne, fun i hi => absurd ⟨i, hi⟩ hne'⟩
    obtain ⟨t, ht1, ht2⟩ := key
    refine ⟨t, fun i hi => ?_⟩
    rcases lt_trichotomy (c i) 0 with h | h | h
    · have := ht2 i (Finset.mem_filter.2 ⟨hi, h⟩)
      rw [le_div_iff_of_neg h] at this
      linarith
    · simpa [h] using h0 i hi h
    · have := ht1 i (Finset.mem_filter.2 ⟨hi, h⟩)
      rw [div_le_iff₀ h] at this
      linarith

/-- The projection of a polyhedron is a polyhedron. -/
theorem fourierMotzkin (ev : W →ₗ[ℝ] (E → ℝ)) (k : ℕ) :
    ∀ S : Finset (W × (Fin k → ℝ)), ∃ T : Finset W, ∀ x,
      (∃ y : Fin k → ℝ, ∀ p ∈ S, 0 ≤ ev p.1 x + ∑ i, p.2 i * y i) ↔ ∀ g ∈ T, 0 ≤ ev g x := by
  classical
  induction k with
  | zero =>
    intro S
    refine ⟨S.image Prod.fst, fun x => ?_⟩
    simp
  | succ k ih =>
    intro S
    let S' : Finset (W × (Fin k → ℝ)) :=
      (S.filter fun p => p.2 0 = 0).image (fun p => (p.1, Fin.tail p.2)) ∪
      ((S ×ˢ S).filter fun p => 0 < p.1.2 0 ∧ p.2.2 0 < 0).image
        (fun p => (p.1.2 0 • p.2.1 - p.2.2 0 • p.1.1,
          p.1.2 0 • Fin.tail p.2.2 - p.2.2 0 • Fin.tail p.1.2))
    obtain ⟨T, hT⟩ := ih S'
    refine ⟨T, fun x => ?_⟩
    rw [← hT x]
    have e1 : (∃ y : Fin (k + 1) → ℝ, ∀ p ∈ S, 0 ≤ ev p.1 x + ∑ i, p.2 i * y i) ↔
        ∃ y : Fin k → ℝ, ∃ t : ℝ, ∀ p ∈ S,
          0 ≤ (ev p.1 x + ∑ i, Fin.tail p.2 i * y i) + p.2 0 * t := by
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
    rw [fourierMotzkin_one S (fun p => ev p.1 x + ∑ i, Fin.tail p.2 i * y i) (fun p => p.2 0)]
    have hcomb : ∀ p q : W × (Fin (k + 1) → ℝ),
        ev (p.2 0 • q.1 - q.2 0 • p.1) x +
          ∑ i, (p.2 0 • Fin.tail q.2 - q.2 0 • Fin.tail p.2) i * y i =
        p.2 0 * (ev q.1 x + ∑ i, Fin.tail q.2 i * y i) -
          q.2 0 * (ev p.1 x + ∑ i, Fin.tail p.2 i * y i) := by
      intro p q
      simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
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

end FM

/-! ### Affine functionals -/

/-- The affine functional `x ↦ p₀ + Σ pᵢ xᵢ`. -/
def aff {n : ℕ} : (ℝ × (Fin n → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) → ℝ) where
  toFun p x := p.1 + ∑ i, p.2 i * x i
  map_add' p q := by
    ext x; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    ext x; simp [mul_add, Finset.mul_sum, mul_assoc]

theorem aff_apply {n : ℕ} (p : ℝ × (Fin n → ℝ)) (x : Fin n → ℝ) :
    aff p x = p.1 + ∑ i, p.2 i * x i := rfl

theorem sum_single_mul {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    ∑ j, (Pi.single i c : Fin n → ℝ) j * x j = c * x i := by
  rw [Finset.sum_eq_single i] <;> simp +contextual

/-- The convex hull of a finite set is given by finitely many affine inequalities. -/
theorem convexHull_eq_ineqs {n : ℕ} (V : Finset (Fin n → ℝ)) :
    ∃ T : Finset (ℝ × (Fin n → ℝ)),
      convexHull ℝ (V : Set (Fin n → ℝ)) = {x | ∀ g ∈ T, 0 ≤ aff g x} := by
  classical
  let e := V.equivFin
  let v : Fin V.card → (Fin n → ℝ) := fun i => (e.symm i : Fin n → ℝ)
  let S : Finset ((ℝ × (Fin n → ℝ)) × (Fin V.card → ℝ)) :=
    Finset.univ.image (fun i : Fin V.card => ((0 : ℝ × (Fin n → ℝ)), Pi.single i (1 : ℝ))) ∪
    {(((1 : ℝ), 0), fun _ => -1), (((-1 : ℝ), 0), fun _ => 1)} ∪
    (Finset.univ.image (fun j : Fin n => (((0 : ℝ), Pi.single j (1 : ℝ)), fun i => -v i j)) ∪
    Finset.univ.image (fun j : Fin n => (((0 : ℝ), Pi.single j (-1 : ℝ)), fun i => v i j)))
  obtain ⟨T, hT⟩ := fourierMotzkin (aff (n := n)) V.card S
  refine ⟨T, ?_⟩
  have hS : ∀ x (y : Fin V.card → ℝ), (∀ p ∈ S, 0 ≤ aff p.1 x + ∑ i, p.2 i * y i) ↔
      (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∑ i, y i • v i = x := by
    intro x y
    have h1 : (∑ i, y i • v i = x) ↔ ∀ j, ∑ i, v i j * y i = x j := by
      rw [funext_iff]
      refine forall_congr' fun j => ?_
      simp [Finset.sum_apply, mul_comm]
    rw [h1]
    simp only [S, Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_univ,
      forall_true_left, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      aff_apply, sum_single_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul,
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

/-! ### Cell decomposition -/

/-- The open box `(a,b)ⁿ`. -/
def OBox (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ioo a b

theorem mem_OBox {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} : x ∈ OBox n a b ↔ ∀ i, x i ∈ Set.Ioo a b := by
  simp [OBox]

theorem measurableSet_OBox (n : ℕ) (a b : ℝ) : MeasurableSet (OBox n a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem volume_OBox_lt_top (n : ℕ) (a b : ℝ) : volume (OBox n a b) < ⊤ := by
  rw [OBox, volume_pi_pi]
  exact ENNReal.prod_lt_top fun i _ => by simp

theorem cons_mem_OBox {n : ℕ} {a b : ℝ} {t : ℝ} {x : Fin n → ℝ} :
    (Fin.cons t x : Fin (n + 1) → ℝ) ∈ OBox (n + 1) a b ↔ t ∈ Set.Ioo a b ∧ x ∈ OBox n a b := by
  simp only [mem_OBox, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

theorem OBox_subset_Icc (n : ℕ) (a b : ℝ) : OBox n a b ⊆ Set.Icc (fun _ => a) (fun _ => b) :=
  fun _ hx => ⟨fun i => (mem_OBox.1 hx i).1.le, fun i => (mem_OBox.1 hx i).2.le⟩

/-- Fubini on a box, first coordinate inside. -/
theorem setIntegral_OBox_succ {n : ℕ} {a b : ℝ} {F : (Fin (n + 1) → ℝ) → ℂ}
    (hF : IntegrableOn F (OBox (n + 1) a b)) :
    ∫ x in OBox (n + 1) a b, F x =
      ∫ x in OBox n a b, ∫ t in Set.Ioo a b, F (Fin.cons t x) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hs : ∀ z : ℝ × (Fin n → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z = Fin.cons z.1 z.2 := by
    intro z
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹'
      (OBox (n + 1) a b) = Set.Ioo a b ×ˢ OBox n a b := by
    ext ⟨t, x⟩
    rw [Set.mem_preimage, hs]
    exact cons_mem_OBox
  have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F
    (OBox (n + 1) a b)
  have h2 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2 hF
  rw [hpre] at h1 h2
  rw [← h1]
  simp only [Function.comp_def, hs] at h2 ⊢
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ h2]

theorem integrableOn_of_bdd {n : ℕ} {a b C : ℝ} {F : (Fin n → ℝ) → ℂ} (hm : Measurable F)
    (hC : ∀ x ∈ OBox n a b, ‖F x‖ ≤ C) : IntegrableOn F (OBox n a b) := by
  have : IsFiniteMeasure (volume.restrict (OBox n a b)) :=
    ⟨by simpa using volume_OBox_lt_top n a b⟩
  exact Integrable.of_bound hm.aestronglyMeasurable C
    ((ae_restrict_iff' (measurableSet_OBox n a b)).2 (Filter.Eventually.of_forall hC))

/-- Constant sign on a set. -/
def Tri {α : Type*} (O : Set α) (u : α → ℝ) : Prop :=
  (∀ x ∈ O, 0 < u x) ∨ (∀ x ∈ O, u x < 0) ∨ (∀ x ∈ O, u x = 0)

/-- Cutting an interval with moving end points at finitely many moving points. -/
theorem cut_interval {W α : Type*} (ev : W → α → ℝ) (O : Set α) (S : Set W)
    (hS : ∀ g ∈ S, ∀ g' ∈ S, Tri O fun x => ev g x - ev g' x) (l : List W) (hl : ∀ g ∈ l, g ∈ S) :
    ∀ u ∈ S, ∀ v ∈ S, (∀ x ∈ O, ev u x < ev v x) →
      ∃ (κ : Type) (_ : Fintype κ) (a b : κ → W),
        (∀ k, a k ∈ S ∧ b k ∈ S) ∧ (∀ k, ∀ x ∈ O, ev (a k) x < ev (b k) x) ∧
        (∀ k, ∀ x ∈ O, ev u x ≤ ev (a k) x ∧ ev (b k) x ≤ ev v x) ∧
        (∀ k, ∀ g ∈ l, (∀ x ∈ O, ev g x ≤ ev (a k) x) ∨ (∀ x ∈ O, ev (b k) x ≤ ev g x)) ∧
        ∀ x ∈ O, ∀ φ : ℝ → ℂ, IntervalIntegrable φ volume (ev u x) (ev v x) →
          ∫ t in (ev u x)..(ev v x), φ t = ∑ k, ∫ t in (ev (a k) x)..(ev (b k) x), φ t := by
  induction l with
  | nil =>
    intro u hu v hv huv
    exact ⟨Unit, inferInstance, fun _ => u, fun _ => v, fun _ => ⟨hu, hv⟩, fun _ => huv,
      fun _ x hx => ⟨le_rfl, le_rfl⟩, by simp, fun x hx φ hφ => by simp⟩
  | cons g l ih =>
    intro u hu v hv huv
    have ih' := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have hg : g ∈ S := hl g List.mem_cons_self
    have easy : ((∀ x ∈ O, ev g x ≤ ev u x) ∨ (∀ x ∈ O, ev v x ≤ ev g x)) ∨
        ((∀ x ∈ O, ev u x < ev g x) ∧ (∀ x ∈ O, ev g x < ev v x)) := by
      rcases hS g hg u hu with h | h | h
      · rcases hS g hg v hv with h' | h' | h'
        · exact Or.inl (Or.inr fun x hx => by have := h' x hx; linarith)
        · exact Or.inr ⟨fun x hx => by have := h x hx; linarith,
            fun x hx => by have := h' x hx; linarith⟩
        · exact Or.inl (Or.inr fun x hx => by have := h' x hx; linarith)
      · exact Or.inl (Or.inl fun x hx => by have := h x hx; linarith)
      · exact Or.inl (Or.inl fun x hx => by have := h x hx; linarith)
    rcases easy with h | ⟨h1, h2⟩
    · obtain ⟨κ, _, a, b, hab, hlt, hin, hsep, hint⟩ := ih' u hu v hv huv
      refine ⟨κ, inferInstance, a, b, hab, hlt, hin, fun k g' hg' => ?_, hint⟩
      rcases List.mem_cons.1 hg' with rfl | hg'
      · rcases h with h | h
        · exact Or.inl fun x hx => (h x hx).trans (hin k x hx).1
        · exact Or.inr fun x hx => (hin k x hx).2.trans (h x hx)
      · exact hsep k g' hg'
    · obtain ⟨κ, _, a, b, hab, hlt, hin, hsep, hint⟩ := ih' u hu g hg h1
      obtain ⟨κ', _, a', b', hab', hlt', hin', hsep', hint'⟩ := ih' g hg v hv h2
      refine ⟨κ ⊕ κ', inferInstance, Sum.elim a a', Sum.elim b b', ?_, ?_, ?_, ?_, ?_⟩
      · rintro (k | k); exacts [hab k, hab' k]
      · rintro (k | k); exacts [hlt k, hlt' k]
      · rintro (k | k) x hx
        · exact ⟨(hin k x hx).1, (hin k x hx).2.trans (h2 x hx).le⟩
        · exact ⟨(h1 x hx).le.trans (hin' k x hx).1, (hin' k x hx).2⟩
      · rintro (k | k) g' hg'
        · rcases List.mem_cons.1 hg' with rfl | hg'
          · exact Or.inr fun x hx => (hin k x hx).2
          · exact hsep k g' hg'
        · rcases List.mem_cons.1 hg' with rfl | hg'
          · exact Or.inl fun x hx => (hin' k x hx).1
          · exact hsep' k g' hg'
      · intro x hx φ hφ
        have i1 : IntervalIntegrable φ volume (ev u x) (ev g x) := hφ.mono_set (by
          rw [Set.uIcc_of_le (h1 x hx).le, Set.uIcc_of_le (huv x hx).le]
          exact Set.Icc_subset_Icc le_rfl (h2 x hx).le)
        have i2 : IntervalIntegrable φ volume (ev g x) (ev v x) := hφ.mono_set (by
          rw [Set.uIcc_of_le (h2 x hx).le, Set.uIcc_of_le (huv x hx).le]
          exact Set.Icc_subset_Icc (h1 x hx).le le_rfl)
        rw [Fintype.sum_sum_type, ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
          hint x hx φ i1, hint' x hx φ i2]
        rfl

/-- Evaluation of a tuple of polynomials. -/
noncomputable def evT {n m : ℕ} (ψ : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin m → ℝ := fun i => eval x (ψ i)

theorem continuous_evT {n m : ℕ} (ψ : Fin m → MvPolynomial (Fin n) ℝ) : Continuous (evT ψ) :=
  continuous_pi fun i => MvPolynomial.continuous_eval (ψ i)

/-- A cell decomposition of `(-R,R)ⁿ` adapted to the affine functionals in `L`, with polynomial
parametrisations of the cells by the cube. -/
def HasCells (n : ℕ) (R : ℝ) (L : Finset (ℝ × (Fin n → ℝ))) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ψ : ι → Fin n → MvPolynomial (Fin n) ℝ)
    (J : ι → MvPolynomial (Fin n) ℝ),
    (∀ i, ∀ x ∈ OBox n 0 1, 0 < eval x (J i)) ∧
    (∀ i, ∀ x ∈ OBox n 0 1, evT (ψ i) x ∈ OBox n (-R) R) ∧
    (∀ i, ∀ p ∈ L, Tri (OBox n 0 1) fun x => aff p (evT (ψ i) x)) ∧
    (∀ i, ∀ p : MvPolynomial (Fin n) ℂ, (∀ x ∈ OBox n 0 1, evR p (evT (ψ i) x) = 0) → p = 0) ∧
    ∀ φ : (Fin n → ℝ) → ℂ, Measurable φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) →
      ∫ x in OBox n (-R) R, φ x =
        ∑ i, ∫ x in OBox n 0 1, (eval x (J i) : ℂ) * φ (evT (ψ i) x)

theorem hasCells_zero (R : ℝ) (L : Finset (ℝ × (Fin 0 → ℝ))) : HasCells 0 R L := by
  refine ⟨Unit, inferInstance, fun _ i => i.elim0, fun _ => 1, by simp,
    fun _ x hx => mem_OBox.2 fun i => i.elim0, fun _ p hp => ?_, fun _ p hp => ?_, ?_⟩
  · simp only [Tri, aff_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rcases lt_trichotomy p.1 0 with h | h | h
    · exact Or.inr (Or.inl fun _ _ => h)
    · exact Or.inr (Or.inr fun _ _ => h)
    · exact Or.inl fun _ _ => h
  · have h := hp 0 (mem_OBox.2 fun i => i.elim0)
    refine MvPolynomial.funext fun x => ?_
    rw [map_zero, ← h, evR]
    congr 2
    ext i; exact i.elim0
  · intro φ _ _
    have : ∀ a b, OBox 0 a b = Set.univ := fun a b => by ext x; simp [mem_OBox]
    simp only [this, Measure.restrict_univ, Finset.univ_unique, Finset.sum_singleton, map_one,
      Complex.ofReal_one, one_mul]
    congr 1
    ext x
    congr 1
    ext i; exact i.elim0

/-- Composition of an affine functional with a tuple of polynomials. -/
noncomputable def affP {n m : ℕ} (g : ℝ × (Fin m → ℝ)) (ψ : Fin m → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ := C g.1 + ∑ j, C (g.2 j) * ψ j

theorem eval_affP {n m : ℕ} (g : ℝ × (Fin m → ℝ)) (ψ : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : eval x (affP g ψ) = aff g (evT ψ x) := by
  simp [affP, aff_apply, evT]

theorem eval_cons_rename {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : ℝ) (x : Fin n → ℝ) :
    eval (Fin.cons s x : Fin (n + 1) → ℝ) (rename Fin.succ p) = eval x p := by
  rw [eval_rename]; rfl

theorem exists_bound_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a b : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ OBox n a b, |eval x p| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := fun _ : Fin n => a) (b := fun _ => b)).exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval p).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x (OBox_subset_Icc _ _ _ hx)).trans
    (le_max_left _ _)⟩

theorem measurable_cons {n : ℕ} :
    Measurable fun z : (Fin n → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (n + 1) → ℝ) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_snd
  · exact (measurable_pi_apply j).comp measurable_fst

theorem measurable_inner {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℂ} (hF : Measurable F) (a b : ℝ) :
    Measurable fun x : Fin n → ℝ => ∫ t in Set.Ioo a b, F (Fin.cons t x) :=
  ((hF.comp measurable_cons).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioo a b))).measurable

theorem norm_inner_le {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℂ} {a b C : ℝ} {x : Fin n → ℝ}
    (hC : ∀ t ∈ Set.Ioo a b, ‖F (Fin.cons t x)‖ ≤ C) :
    ‖∫ t in Set.Ioo a b, F (Fin.cons t x)‖ ≤ C * volume.real (Set.Ioo a b) :=
  norm_setIntegral_le_of_norm_le_const (by simp) hC

theorem aff_cons {n : ℕ} (p : ℝ × (Fin (n + 1) → ℝ)) (t : ℝ) (x : Fin n → ℝ) :
    aff p (Fin.cons t x) = aff (p.1, Fin.tail p.2) x + p.2 0 * t := by
  simp only [aff_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  ring

theorem aff_const {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : aff (c, 0) x = c := by
  simp [aff_apply]

theorem setIntegral_segment (A B : ℝ) (φ : ℝ → ℂ) :
    ∫ s in Set.Ioo (0 : ℝ) 1, ((B - A : ℝ) : ℂ) * φ (A + s * (B - A)) = ∫ t in A..B, φ t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  have := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) φ (B - A) A
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at this
  rw [← this, Complex.real_smul]
  congr 2
  ext s
  congr 1
  ring

theorem hasCells_succ {n : ℕ} {R : ℝ} (hR : 0 < R)
    (ih : ∀ L : Finset (ℝ × (Fin n → ℝ)), HasCells n R L) (L : Finset (ℝ × (Fin (n + 1) → ℝ))) :
    HasCells (n + 1) R L := by
  classical
  let tl : ℝ × (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ) := fun p => (p.1, Fin.tail p.2)
  let root : ℝ × (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ) := fun p => (-(p.2 0)⁻¹) • tl p
  let G : Finset (ℝ × (Fin n → ℝ)) := L.image root ∪ {(R, 0), (-R, 0)}
  obtain ⟨ι, _, ψ, J, hJ, hbox, htri, hinj, hint⟩ :=
    ih ((G ×ˢ G).image (fun q => q.1 - q.2) ∪ L.image tl)
  let O := OBox n 0 1
  let ev : ι → (ℝ × (Fin n → ℝ)) → (Fin n → ℝ) → ℝ := fun i g x => aff g (evT (ψ i) x)
  have hGtri : ∀ i, ∀ g ∈ (G : Set (ℝ × (Fin n → ℝ))), ∀ g' ∈ (G : Set (ℝ × (Fin n → ℝ))),
      Tri O fun x => ev i g x - ev i g' x := by
    intro i g hg g' hg'
    have := htri i (g - g') (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨(g, g'), Finset.mem_product.2 ⟨hg, hg'⟩, rfl⟩))
    simpa only [map_sub, Pi.sub_apply] using! this
  have hRG : (R, 0) ∈ (G : Set (ℝ × (Fin n → ℝ))) := by simp [G]
  have hRG' : (-R, 0) ∈ (G : Set (ℝ × (Fin n → ℝ))) := by simp [G]
  have hcut := fun i => cut_interval (ev i) O (G : Set (ℝ × (Fin n → ℝ))) (hGtri i) G.toList
    (fun g hg => by simpa using hg) (-R, 0) hRG' (R, 0) hRG
    (fun x _ => by simp only [ev, aff_const]; linarith)
  choose κ hκ a b hab hlt hin hsep hcutint using hcut
  let A : ∀ i, κ i → MvPolynomial (Fin (n + 1)) ℝ := fun i k => rename Fin.succ (affP (a i k) (ψ i))
  let B : ∀ i, κ i → MvPolynomial (Fin (n + 1)) ℝ := fun i k => rename Fin.succ (affP (b i k) (ψ i))
  let ψ' : (Σ i, κ i) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ := fun z =>
    Fin.cons (A z.1 z.2 + X 0 * (B z.1 z.2 - A z.1 z.2)) fun j => rename Fin.succ (ψ z.1 j)
  let J' : (Σ i, κ i) → MvPolynomial (Fin (n + 1)) ℝ := fun z =>
    (B z.1 z.2 - A z.1 z.2) * rename Fin.succ (J z.1)
  have hψ' : ∀ z s x, evT (ψ' z) (Fin.cons s x) =
      Fin.cons (ev z.1 (a z.1 z.2) x + s * (ev z.1 (b z.1 z.2) x - ev z.1 (a z.1 z.2) x))
        (evT (ψ z.1) x) := by
    intro z s x
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [evT, ψ', A, B, eval_cons_rename, eval_affP, ev]
    · simp [evT, ψ', eval_cons_rename]
  have hJ' : ∀ z s x, eval (Fin.cons s x : Fin (n + 1) → ℝ) (J' z) =
      (ev z.1 (b z.1 z.2) x - ev z.1 (a z.1 z.2) x) * eval x (J z.1) := by
    intro z s x
    simp [J', A, B, eval_cons_rename, eval_affP, ev]
  have hforall : ∀ P : (Fin (n + 1) → ℝ) → Prop,
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ O, P (Fin.cons s x)) → ∀ y ∈ OBox (n + 1) 0 1, P y := by
    intro P h y hy
    rw [← Fin.cons_self_tail y] at hy ⊢
    exact h _ (cons_mem_OBox.1 hy).1 _ (cons_mem_OBox.1 hy).2
  have hbetw : ∀ i k, ∀ x ∈ O, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ev i (a i k) x < ev i (a i k) x + s * (ev i (b i k) x - ev i (a i k) x) ∧
      ev i (a i k) x + s * (ev i (b i k) x - ev i (a i k) x) < ev i (b i k) x := by
    intro i k x hx s hs
    have := sub_pos.2 (hlt i k x hx)
    constructor <;> nlinarith [hs.1, hs.2, mul_pos hs.1 this, mul_pos (sub_pos.2 hs.2) this]
  refine ⟨Σ i, κ i, inferInstance, ψ', J', ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    refine hforall _ fun s hs x hx => ?_
    rw [hJ']
    exact mul_pos (sub_pos.2 (hlt _ _ x hx)) (hJ _ x hx)
  · intro z
    refine hforall _ fun s hs x hx => ?_
    rw [hψ', cons_mem_OBox]
    have h1 := hbetw z.1 z.2 x hx s hs
    have h2 := hin z.1 z.2 x hx
    simp only [ev, aff_const] at h1 h2
    exact ⟨⟨h2.1.trans_lt h1.1, h1.2.trans_le h2.2⟩, hbox _ x hx⟩
  · intro z p hp
    by_cases hc : p.2 0 = 0
    · have h1 := htri z.1 (tl p) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
      rcases h1 with h | h | h
      · exact Or.inl (hforall _ fun s hs x hx => by
          simp only [hψ', aff_cons, hc, zero_mul, add_zero]; exact h x hx)
      · exact Or.inr (Or.inl (hforall _ fun s hs x hx => by
          simp only [hψ', aff_cons, hc, zero_mul, add_zero]; exact h x hx))
      · exact Or.inr (Or.inr (hforall _ fun s hs x hx => by
          simp only [hψ', aff_cons, hc, zero_mul, add_zero]; exact h x hx))
    · have hr : ∀ t x, aff p (Fin.cons t x) = p.2 0 * (t - aff (root p) x) := by
        intro t x
        have : aff (root p) x = -(p.2 0)⁻¹ * aff (tl p) x := by
          simp only [root, map_smul, Pi.smul_apply, smul_eq_mul]
        rw [aff_cons, this]
        field_simp
        ring
      have hside : (∀ y ∈ OBox (n + 1) 0 1, 0 < evT (ψ' z) y 0 -
            aff (root p) (Fin.tail (evT (ψ' z) y))) ∨
          (∀ y ∈ OBox (n + 1) 0 1, evT (ψ' z) y 0 -
            aff (root p) (Fin.tail (evT (ψ' z) y)) < 0) := by
        rcases hsep z.1 z.2 (root p) (by
          rw [Finset.mem_toList]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)) with h | h
        · refine Or.inl (hforall _ fun s hs x hx => ?_)
          rw [hψ', Fin.cons_zero, Fin.tail_cons]
          have := h x hx
          have := (hbetw z.1 z.2 x hx s hs).1
          simp only [ev] at *
          linarith
        · refine Or.inr (hforall _ fun s hs x hx => ?_)
          rw [hψ', Fin.cons_zero, Fin.tail_cons]
          have := h x hx
          have := (hbetw z.1 z.2 x hx s hs).2
          simp only [ev] at *
          linarith
      have hr' : ∀ y : Fin (n + 1) → ℝ, aff p y = p.2 0 * (y 0 - aff (root p) (Fin.tail y)) := by
        intro y
        rw [← hr, Fin.cons_self_tail]
      rcases lt_or_gt_of_ne hc with hc | hc <;> rcases hside with h | h
      · exact Or.inr (Or.inl fun y hy => by
          simp only [hr']; exact mul_neg_of_neg_of_pos hc (h y hy))
      · exact Or.inl fun y hy => by
          simp only [hr']; exact mul_pos_of_neg_of_neg hc (h y hy)
      · exact Or.inl fun y hy => by
          simp only [hr']; exact mul_pos hc (h y hy)
      · exact Or.inr (Or.inl fun y hy => by
          simp only [hr']; exact mul_neg_of_pos_of_neg hc (h y hy))
  · intro z p hp
    apply (finSuccEquiv ℂ n).injective
    rw [map_zero]
    ext1 d
    rw [Polynomial.coeff_zero]
    apply hinj z.1
    intro x hx
    let q : Polynomial ℂ := Polynomial.map (eval fun i => ((evT (ψ z.1) x i : ℝ) : ℂ))
      (finSuccEquiv ℂ n p)
    have hq : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      let f : ℝ → ℂ := fun s =>
        ((ev z.1 (a z.1 z.2) x + s * (ev z.1 (b z.1 z.2) x - ev z.1 (a z.1 z.2) x) : ℝ) : ℂ)
      have hf : Function.Injective f := by
        intro s s' h
        have h := Complex.ofReal_injective h
        exact mul_right_cancel₀ (sub_pos.2 (hlt z.1 z.2 x hx)).ne' (add_left_cancel h)
      refine ((Set.Ioo_infinite (zero_lt_one' ℝ)).image hf.injOn).mono ?_
      rintro _ ⟨s, hs, rfl⟩
      have h := hp (Fin.cons s x) (cons_mem_OBox.2 ⟨hs, hx⟩)
      rw [hψ', evR] at h
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← h, ← eval_eq_eval_mv_eval']
      congr 2
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [f]
    have := congrArg (fun r => Polynomial.coeff r d) hq
    simpa [q, Polynomial.coeff_map, evR] using this
  · rintro φ hφ ⟨C, hC⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    rw [setIntegral_OBox_succ (integrableOn_of_bdd hφ fun x _ => hC x),
      hint _ (measurable_inner hφ _ _) ⟨_, fun x => norm_inner_le fun t _ => hC _⟩,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    let F : κ i → (Fin (n + 1) → ℝ) → ℂ := fun k y =>
      (eval y (J' ⟨i, k⟩) : ℂ) * φ (evT (ψ' ⟨i, k⟩) y)
    have hFm : ∀ k, Measurable (F k) := fun k =>
      (Complex.measurable_ofReal.comp (MvPolynomial.continuous_eval _).measurable).mul
        (hφ.comp (continuous_evT _).measurable)
    have hFb : ∀ k, ∃ D, ∀ y ∈ OBox (n + 1) 0 1, ‖F k y‖ ≤ D := by
      intro k
      obtain ⟨D, hD0, hD⟩ := exists_bound_eval (J' ⟨i, k⟩) 0 1
      refine ⟨D * C, fun y hy => ?_⟩
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hD y hy) (hC _) (norm_nonneg _) hD0
    choose D hD using hFb
    have e1 : ∀ k, ∫ y in OBox (n + 1) 0 1, F k y =
        ∫ x in OBox n 0 1, ∫ s in Set.Ioo (0 : ℝ) 1, F k (Fin.cons s x) := fun k =>
      setIntegral_OBox_succ (integrableOn_of_bdd (hFm k) (hD k))
    change _ = ∑ k, ∫ y in OBox (n + 1) 0 1, F k y
    simp only [e1]
    rw [← integral_finsetSum _ fun k _ => integrableOn_of_bdd (measurable_inner (hFm k) _ _)
      fun x hx => norm_inner_le fun t ht => hD k _ (cons_mem_OBox.2 ⟨ht, hx⟩)]
    refine setIntegral_congr_fun (measurableSet_OBox _ _ _) fun x hx => ?_
    have hii : IntervalIntegrable (fun t => φ (Fin.cons t (evT (ψ i) x))) volume
        (ev i (-R, 0) x) (ev i (R, 0) x) := by
      rw [intervalIntegrable_iff]
      have : IsFiniteMeasure (volume.restrict
          (Set.uIoc (ev i (-R, 0) x) (ev i (R, 0) x))) := ⟨by simp [Set.uIoc]⟩
      refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun t => hC _)
      exact (hφ.comp (measurable_cons.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    have h := hcutint i x hx _ hii
    simp only [ev, aff_const] at h
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← setIntegral_segment, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [F, hJ', hψ', ev]
    push_cast
    ring

theorem hasCells (n : ℕ) {R : ℝ} (hR : 0 < R) (L : Finset (ℝ × (Fin n → ℝ))) :
    HasCells n R L := by
  induction n with
  | zero => exact hasCells_zero R L
  | succ n ih => exact hasCells_succ hR ih L

/-! ### Pull-back of integrals over finite unions of polytopes to cubes -/

/-- The pull-back `p ↦ p ∘ ψ` of complex polynomials along a real polynomial map `ψ`. -/
noncomputable def pull {n m : ℕ} (ψ : Fin m → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun j => MvPolynomial.map Complex.ofRealHom (ψ j)

theorem evR_map_ofReal {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    evR (MvPolynomial.map Complex.ofRealHom p) x = (eval x p : ℂ) := by
  rw [evR, eval_map]
  exact (eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x p).symm

theorem evR_pull {n m : ℕ} (ψ : Fin m → MvPolynomial (Fin n) ℝ) (p : MvPolynomial (Fin m) ℂ)
    (x : Fin n → ℝ) : evR (pull ψ p) x = evR p (evT ψ x) := by
  have h : ((eval fun i => (x i : ℂ)).comp (pull ψ).toRingHom) =
      eval fun i => ((evT ψ x i : ℝ) : ℂ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [pull]
    · intro i
      have := evR_map_ofReal (ψ i) x
      simpa [pull, evT, evR] using this
  exact congrArg (fun f : MvPolynomial (Fin m) ℂ →+* ℂ => f p) h

theorem continuous_evR_poly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : Continuous (evR p) :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

theorem OBox_ae_eq_Icc (n : ℕ) : OBox n 0 1 =ᵐ[volume] Set.Icc (0 : Fin n → ℝ) 1 :=
  Measure.univ_pi_Ioo_ae_eq_Icc

/-- **Key lemma.** The integral over a finite union of polytopes is a finite sum of integrals over
cubes, via polynomial maps which are dominant. No condition on the interiors is needed. -/
theorem polytope_cells {n k : ℕ} (V : Fin k → Finset (Fin n → ℝ)) {A : Set (Fin n → ℝ)}
    (hA : A = ⋃ i, convexHull ℝ (V i : Set (Fin n → ℝ))) :
    ∃ (r : ℕ) (ψ : Fin r → Fin n → MvPolynomial (Fin n) ℝ) (J : Fin r → MvPolynomial (Fin n) ℝ),
      (∀ i, ∀ x ∈ OBox n 0 1, 0 < eval x (J i)) ∧
      (∀ i, ∀ x ∈ OBox n 0 1, evT (ψ i) x ∈ A) ∧
      (∀ i, Function.Injective (pull (ψ i))) ∧
      ∀ φ : (Fin n → ℝ) → ℂ, Continuous φ →
        ∫ x in A, φ x =
          ∑ i, ∫ x in Set.Icc (0 : Fin n → ℝ) 1, (eval x (J i) : ℂ) * φ (evT (ψ i) x) := by
  classical
  have hcomp : IsCompact A := by
    rw [hA]
    exact isCompact_iUnion fun i => (V i).finite_toSet.isCompact_convexHull ℝ
  have hmeas : MeasurableSet A := hcomp.measurableSet
  obtain ⟨R, hR, hAR⟩ := hcomp.isBounded.exists_pos_norm_lt
  have hAsub : A ⊆ OBox n (-R) R := fun x hx => mem_OBox.2 fun i =>
    abs_lt.1 ((norm_le_pi_norm x i).trans_lt (hAR x hx))
  choose T hT using fun i => convexHull_eq_ineqs (V i)
  obtain ⟨ι, _, ψ, J, hJ, hbox, htri, hinj, hint⟩ := hasCells n hR (Finset.univ.biUnion T)
  have hdich : ∀ i, (∀ x ∈ OBox n 0 1, evT (ψ i) x ∈ A) ∨
      (∀ x ∈ OBox n 0 1, evT (ψ i) x ∉ A) := by
    intro i
    have h1 : ∀ j, (∀ x ∈ OBox n 0 1, evT (ψ i) x ∈ convexHull ℝ (V j : Set (Fin n → ℝ))) ∨
        (∀ x ∈ OBox n 0 1, evT (ψ i) x ∉ convexHull ℝ (V j : Set (Fin n → ℝ))) := by
      intro j
      rw [hT j]
      by_cases h : ∃ g ∈ T j, ∀ x ∈ OBox n 0 1, aff g (evT (ψ i) x) < 0
      · obtain ⟨g, hg, h⟩ := h
        exact Or.inr fun x hx hx' => (h x hx).not_ge (hx' g hg)
      · refine Or.inl fun x hx g hg => ?_
        rcases htri i g (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hg⟩) with h' | h' | h'
        · exact (h' x hx).le
        · exact absurd ⟨g, hg, h'⟩ h
        · exact (h' x hx).ge
    by_cases h : ∃ j, ∀ x ∈ OBox n 0 1, evT (ψ i) x ∈ convexHull ℝ (V j : Set (Fin n → ℝ))
    · obtain ⟨j, hj⟩ := h
      exact Or.inl fun x hx => hA ▸ Set.mem_iUnion.2 ⟨j, hj x hx⟩
    · refine Or.inr fun x hx hx' => ?_
      rw [hA] at hx'
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx'
      exact (h1 j).elim (fun h' => h ⟨j, h'⟩) fun h' => h' x hx hj
  let P : ι → Prop := fun i => ∀ x ∈ OBox n 0 1, evT (ψ i) x ∈ A
  let e := Fintype.equivFin {i // P i}
  refine ⟨Fintype.card {i // P i}, fun i => ψ (e.symm i), fun i => J (e.symm i),
    fun i => hJ _, fun i => (e.symm i).2, fun i => ?_, fun φ hφ => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro p hp
    refine hinj (e.symm i) p fun x _ => ?_
    rw [← evR_pull, hp, evR, map_zero]
  · obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hφ.continuousOn
    have h1 := hint (A.indicator φ) (hφ.measurable.indicator hmeas) ⟨max C 0, fun x => by
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]; exact (hC x hx).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact le_max_right _ _⟩
    rw [setIntegral_indicator hmeas, Set.inter_eq_self_of_subset_right hAsub] at h1
    rw [h1, Equiv.sum_comp e.symm fun i : {i // P i} => ∫ x in Set.Icc (0 : Fin n → ℝ) 1,
      (eval x (J i) : ℂ) * φ (evT (ψ i) x)]
    have h2 : ∀ i, ¬ P i → ∫ x in OBox n 0 1, (eval x (J i) : ℂ) *
        A.indicator φ (evT (ψ i) x) = 0 := by
      intro i hi
      rw [setIntegral_congr_fun (g := fun _ => (0 : ℂ)) (measurableSet_OBox _ _ _), integral_zero]
      intro x hx
      simp [Set.indicator_of_notMem ((hdich i).resolve_left hi x hx)]
    rw [← Fintype.sum_subtype_add_sum_subtype P, add_eq_left.2
      (Finset.sum_eq_zero fun (i : {i // ¬ P i}) _ => h2 i i.2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← setIntegral_congr_set (OBox_ae_eq_Icc n)]
    refine setIntegral_congr_fun (measurableSet_OBox _ _ _) fun x hx => ?_
    simp only [Set.indicator_of_mem (i.2 x hx)]

/-- The polynomial form of the key lemma. -/
theorem polytope_pullback {n k : ℕ} (V : Fin k → Finset (Fin n → ℝ)) {A : Set (Fin n → ℝ)}
    (hA : A = ⋃ i, convexHull ℝ (V i : Set (Fin n → ℝ))) :
    ∃ (r : ℕ) (ψ : Fin r → Fin n → MvPolynomial (Fin n) ℝ) (J : Fin r → MvPolynomial (Fin n) ℂ),
      (∀ i, Function.Injective (pull (ψ i))) ∧
      ∀ (f h : MvPolynomial (Fin n) ℂ) (m : ℕ),
        ∫ x in A, evR f x ^ m * evR h x =
          polyMoment (n := fun _ : Fin r => n) (fun i => pull (ψ i) f)
            (fun i => pull (ψ i) h * J i) m := by
  obtain ⟨r, ψ, J, -, -, hinj, hint⟩ := polytope_cells V hA
  refine ⟨r, ψ, fun i => MvPolynomial.map Complex.ofRealHom (J i), hinj, fun f h m => ?_⟩
  rw [hint (fun x => evR f x ^ m * evR h x) (((continuous_evR_poly f).pow m).mul (continuous_evR_poly h)),
    polyMoment]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext x
  have : evR (pull (ψ i) h * MvPolynomial.map Complex.ofRealHom (J i)) x =
      evR (pull (ψ i) h) x * evR (MvPolynomial.map Complex.ofRealHom (J i)) x := by
    simp only [evR, map_mul]
  rw [this, evR_pull, evR_pull, evR_map_ofReal]
  ring

/-- Theorem 1.9 (i) of the paper (vanishing part for polynomial data on cubes). -/
def PolyI : Prop :=
  ∀ {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ), (∀ i, f i ≠ 0) →
    (∃ m₀, ∀ m ≥ m₀, polyMoment f h m = 0) → ∀ m, polyMoment f h m = 0

/-- Paper, `cor:polytope`. -/
theorem corollary_polytope (hP : PolyI) {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : f ≠ 0)
    (hv : ∃ m₀, ∀ m ≥ m₀, ∫ x in A, evR f x ^ m * evR h x = 0) :
    ∀ m, ∫ x in A, evR f x ^ m * evR h x = 0 := by
  obtain ⟨-, k, V, -, hA⟩ := hA
  obtain ⟨r, ψ, J, hinj, hint⟩ := polytope_pullback V hA
  simp only [hint] at hv ⊢
  exact hP _ _ (fun i => (map_ne_zero_iff _ (hinj i)).2 hf) hv

theorem IsPolytopeUnion.isCompact {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A) :
    IsCompact A := by
  obtain ⟨-, k, V, -, rfl⟩ := hA
  exact isCompact_iUnion fun i => (V i).finite_toSet.isCompact_convexHull ℝ

/-- The subspace `V = {g | ∫_A g h = 0}`. -/
noncomputable def momentKernel {n : ℕ} (A : Set (Fin n → ℝ)) (hA : IsCompact A)
    (h : MvPolynomial (Fin n) ℂ) : Submodule ℂ (MvPolynomial (Fin n) ℂ) where
  carrier := {g | ∫ x in A, evR g x * evR h x = 0}
  zero_mem' := by simp [evR]
  add_mem' := by
    intro g g' hg hg'
    rw [Set.mem_ofPred_eq] at *
    have hi : ∀ g : MvPolynomial (Fin n) ℂ, IntegrableOn (fun x => evR g x * evR h x) A := fun g =>
      ((continuous_evR_poly g).mul (continuous_evR_poly h)).continuousOn.integrableOn_compact hA
    have := integral_add (hi g) (hi g')
    rw [hg, hg', add_zero] at this
    rw [← this]
    simp only [evR, map_add, add_mul]
  smul_mem' := by
    intro c g hg
    rw [Set.mem_ofPred_eq] at *
    have : ∀ x, evR (c • g) x * evR h x = c * (evR g x * evR h x) := fun x => by
      simp only [evR, smul_eval]; ring
    simp only [this, integral_const_mul, hg, mul_zero]

theorem mem_momentKernel {n : ℕ} {A : Set (Fin n → ℝ)} {hA : IsCompact A}
    {h g : MvPolynomial (Fin n) ℂ} :
    g ∈ momentKernel A hA h ↔ ∫ x in A, evR g x * evR h x = 0 := Iff.rfl

/-- Paper, `cor:zhao`. -/
theorem corollary_zhao (hP : PolyI) {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (h : MvPolynomial (Fin n) ℂ) (hh : ∫ x in A, evR h x ≠ 0) :
    (∀ f, (∃ m₀, ∀ m ≥ m₀, f ^ m ∈ momentKernel A hA.isCompact h) → f = 0) ∧
      IsMathieuSubspace (momentKernel A hA.isCompact h) := by
  have h1 : ∀ f, (∃ m₀, ∀ m ≥ m₀, f ^ m ∈ momentKernel A hA.isCompact h) → f = 0 := by
    intro f hf
    by_contra hf0
    have := corollary_polytope hP hA f h hf0 (by
      simpa only [mem_momentKernel, evR, map_pow] using hf) 0
    simp only [pow_zero, one_mul] at this
    exact hh this
  refine ⟨h1, fun f hf g => ⟨1, fun m hm => ?_⟩⟩
  rw [h1 f ⟨1, hf⟩, zero_pow (by omega), mul_zero]
  exact Submodule.zero_mem _

end SemialgMoments

end
