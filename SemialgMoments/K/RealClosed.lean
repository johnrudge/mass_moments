module

public import SemialgMoments.K.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.Algebra.Order.Field.Subfield
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Order

/-!
# Real closed subfields of `ℝ`

`isRealClosed_iff`: a subfield `k ⊆ ℝ` is real closed (Mathlib's `IsRealClosed`) iff every real
number which is algebraic over `k` lies in `k`.

`→` is the theorem of Artin and Schreier. Proof: in a finite Galois extension `F ⊆ ℂ` of `k` which
contains `i`, the fixed field of a Sylow `2`-subgroup has odd degree over `k`, so it is `k`, and
the Galois group is a `2`-group. If `F ≠ k(i)`, a subgroup of index `2` of the group of `F/k(i)`
gives a quadratic extension of `k(i)`; but every element of `k(i)` is a square in `k(i)`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.K

variable {k : IntermediateField ℚ ℝ}

instance : IsStrictOrderedRing k := Subfield.toIsStrictOrderedRing k.toSubfield

section Forward

variable [IsRealClosed k]

theorem sqrt_mem {a : ℝ} (ha : a ∈ k) : √a ∈ k := by
  rcases le_total a 0 with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos h]; exact zero_mem k
  · obtain ⟨b, hb⟩ := IsSquare.of_nonneg (x := (⟨a, ha⟩ : k)) h
    have hb' : a = (b : ℝ) * b := congrArg Subtype.val hb
    rw [hb', Real.sqrt_mul_self_eq_abs]
    rcases abs_choice (b : ℝ) with h | h <;> rw [h]
    · exact b.2
    · exact neg_mem b.2

theorem mem_of_sq_mem {a : ℝ} (ha : a ^ 2 ∈ k) : a ∈ k := by
  have h := sqrt_mem ha
  rw [Real.sqrt_sq_eq_abs] at h
  rcases abs_choice a with h' | h' <;> rw [h'] at h
  · exact h
  · simpa using neg_mem h

/-- `k(i)` is closed under square roots. -/
theorem adjoinI_of_sq {w : ℂ} (h : w ^ 2 ∈ adjoinI k) : w ∈ adjoinI k := by
  obtain ⟨h1, h2⟩ := h
  have e1 : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [pow_two]
  have hn : w.re ^ 2 + w.im ^ 2 = √((w ^ 2).re ^ 2 + (w ^ 2).im ^ 2) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    simp [pow_two]; ring
  have h3 : w.re ^ 2 + w.im ^ 2 ∈ k := by
    rw [hn]; exact sqrt_mem (add_mem (pow_mem h1 2) (pow_mem h2 2))
  have h2k : (2 : ℝ) ∈ k := ofNat_mem k 2
  rw [e1] at h1
  constructor
  · apply mem_of_sq_mem
    have : w.re ^ 2 = ((w.re ^ 2 + w.im ^ 2) + (w.re ^ 2 - w.im ^ 2)) / 2 := by ring
    rw [this]; exact div_mem (add_mem h3 h1) h2k
  · apply mem_of_sq_mem
    have : w.im ^ 2 = ((w.re ^ 2 + w.im ^ 2) - (w.re ^ 2 - w.im ^ 2)) / 2 := by ring
    rw [this]; exact div_mem (sub_mem h3 h1) h2k

open IntermediateField

/-- The Galois group of a finite Galois extension of a real closed field is a `2`-group. -/
theorem card_gal {F : Type*} [Field F] [Algebra k F] [FiniteDimensional k F] [IsGalois k F] :
    ∃ n, Nat.card Gal(F/k) = 2 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite Gal(F/k) := inferInstance
  let P : Sylow 2 Gal(F/k) := default
  have hodd : Odd (P : Subgroup Gal(F/k)).index :=
    Nat.not_even_iff_odd.1 fun h => P.not_dvd_index h.two_dvd
  have hfin : Module.finrank k (fixedField (P : Subgroup Gal(F/k))) =
      (P : Subgroup Gal(F/k)).index := by
    have h1 := finrank_fixedField_eq_card (F := k) (E := F) (P : Subgroup Gal(F/k))
    have h2 := Module.finrank_mul_finrank k (fixedField (P : Subgroup Gal(F/k))) F
    have h3 := (P : Subgroup Gal(F/k)).card_mul_index
    rw [h1, ← IsGalois.card_aut_eq_finrank k F, ← h3, mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k (fixedField (P : Subgroup Gal(F/k)))
  have hd := (Field.primitive_element_iff_minpoly_natDegree_eq k α).1 hα
  have hint : IsIntegral k α := IsIntegral.of_finite k α
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := minpoly k α)
    (by rw [hd, hfin]; exact hodd)
  have h1 := Polynomial.natDegree_eq_of_degree_eq_some
    (Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint) hr)
  rw [hd, hfin] at h1
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card.1 P.isPGroup')
  refine ⟨n, ?_⟩
  rw [← (P : Subgroup Gal(F/k)).card_mul_index, h1]
  exact (Nat.mul_one _).trans hn

/-- In a finite Galois extension of `k`, a subfield closed under square roots is everything. -/
theorem eq_top_of_sq {F : Type*} [Field F] [Algebra k F] [FiniteDimensional k F] [IsGalois k F]
    (M : IntermediateField k F) (hM : ∀ d : F, d ^ 2 ∈ M → d ∈ M) : M = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite Gal(F/k) := inferInstance
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨n, hn⟩ := card_gal (k := k) (F := F)
  set H := M.fixingSubgroup with hH
  have hMH : fixedField H = M := IsGalois.fixedField_fixingSubgroup M
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (hn ▸ H.card_subgroup_dvd_card)
  rcases m with _ | m
  · have hbot : H = ⊥ := Subgroup.card_eq_one.1 (by simpa using hm)
    rw [← hMH, hbot]; exact fixedField_bot
  exfalso
  obtain ⟨H', hH'⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) 2 (n := m)
    (by rw [hm]; exact pow_dvd_pow 2 m.le_succ)
  have hidx : H'.index = 2 := by
    have h := H'.card_mul_index
    rw [hH', hm, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  have hnor : H'.Normal := Subgroup.normal_of_index_eq_two hidx
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ H' := by
    by_contra hcon
    push Not at hcon
    have : H' = ⊤ := (Subgroup.eq_top_iff' _).2 hcon
    rw [this, Subgroup.index_top] at hidx; omega
  let K' : Subgroup Gal(F/k) := H'.map H.subtype
  have key : fixedField K' ≤ fixedField H := by
    intro α hα
    have hα' : ∀ h ∈ H', (h : Gal(F/k)) α = α := fun h hh =>
      (IntermediateField.mem_fixedField_iff K' α).1 hα h ⟨h, hh, rfl⟩
    have hσα : ∀ h ∈ H', (h : Gal(F/k)) ((σ : Gal(F/k)) α) = (σ : Gal(F/k)) α := by
      intro h hh
      have h1 := hα' _ (hnor.conj_mem h hh σ⁻¹)
      have h2 : (h : Gal(F/k)) * σ = σ * ((σ⁻¹ * h * σ⁻¹⁻¹ : H) : Gal(F/k)) := by
        push_cast; group
      change ((h : Gal(F/k)) * σ) α = _
      rw [h2]
      exact congrArg (σ : Gal(F/k)) h1
    have hcases : ∀ h : H, ((h : Gal(F/k)) α = α ∧
          (h : Gal(F/k)) ((σ : Gal(F/k)) α) = (σ : Gal(F/k)) α) ∨
        ((h : Gal(F/k)) α = (σ : Gal(F/k)) α ∧
          (h : Gal(F/k)) ((σ : Gal(F/k)) α) = α) := by
      intro h
      by_cases hh : h ∈ H'
      · exact .inl ⟨hα' h hh, hσα h hh⟩
      · right
        have h1 : σ⁻¹ * h ∈ H' :=
          (Subgroup.mul_mem_iff_of_index_two hidx).2 (by simp [hσ, hh])
        have h2 : h * σ ∈ H' := (Subgroup.mul_mem_iff_of_index_two hidx).2 (by simp [hσ, hh])
        refine ⟨?_, hα' _ h2⟩
        have h3 := congrArg (σ : Gal(F/k)) (hα' _ h1)
        rw [← h3]
        change _ = ((σ : Gal(F/k)) * ((σ⁻¹ * h : H) : Gal(F/k))) α
        congr 1
        push_cast; group
    have hs : α + (σ : Gal(F/k)) α ∈ fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro h hh
      rcases hcases ⟨h, hh⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [map_add]; exact congrArg₂ _ h1 h2
      · rw [map_add, add_comm α]; exact congrArg₂ _ h1 h2
    have hd : α - (σ : Gal(F/k)) α ∈ fixedField H := by
      rw [hMH]
      apply hM
      rw [← hMH, IntermediateField.mem_fixedField_iff]
      intro h hh
      rcases hcases ⟨h, hh⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [map_pow, map_sub]; exact congrArg₂ (fun a b => (a - b) ^ 2) h1 h2
      · rw [map_pow, map_sub]
        exact (congrArg₂ (fun a b => (a - b) ^ 2) h1 h2).trans (by ring)
    have : α = ((α + (σ : Gal(F/k)) α) + (α - (σ : Gal(F/k)) α)) / 2 := by ring
    rw [this]
    exact div_mem (add_mem hs hd) (ofNat_mem _ 2)
  have hle : H ≤ K' := by
    have := (IntermediateField.le_iff_le (K := fixedField K') (H := H)).1 key
    rwa [fixingSubgroup_fixedField] at this
  have hc : Nat.card K' = 2 ^ m := by
    rw [← hH']; exact Subgroup.card_map_of_injective H.subtype_injective
  have := Subgroup.card_le_of_le hle
  rw [hc, hm, pow_succ] at this
  have : 0 < 2 ^ m := by positivity
  omega

/-- `k(i)` as an extension of `k`. -/
def adjoinI' (k : IntermediateField ℚ ℝ) : IntermediateField k ℂ where
  toSubalgebra := { (adjoinI k).toSubalgebra.toSubsemiring with
    algebraMap_mem' := fun r => (⟨r.2, zero_mem k⟩ : ((r : ℝ) : ℂ) ∈ adjoinI k) }
  inv_mem' := fun _ h => inv_mem (S := IntermediateField ℚ ℂ) (s := adjoinI k) h

omit [IsRealClosed k] in
theorem mem_adjoinI' {z : ℂ} : z ∈ adjoinI' k ↔ z ∈ adjoinI k := Iff.rfl

/-- `k(i)` contains the complex numbers which are algebraic over `k`. -/
theorem adjoinI_of_isAlgebraic {z : ℂ} (hz : IsAlgebraic k z) : z ∈ adjoinI k := by
  classical
  let p : Polynomial k := minpoly k z
  have hp : p ≠ 0 := minpoly.ne_zero hz.isIntegral
  let F := IntermediateField.adjoin k (p.rootSet ℂ)
  have hsp : p.IsSplittingField k F :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional k F := Polynomial.IsSplittingField.finiteDimensional F p
  have : Normal k F := Normal.of_isSplittingField p
  have : CharZero k := inferInstance
  have : IsGalois k F := { }
  have hzF : z ∈ F := IntermediateField.subset_adjoin _ _
    ((Polynomial.mem_rootSet_of_ne hp).2 (minpoly.aeval k z))
  have h := eq_top_of_sq (k := k) ((adjoinI' k).comap F.val) fun d hd => adjoinI_of_sq (k := k) (by
    have : ((d ^ 2 : F) : ℂ) ∈ adjoinI k := hd
    simpa using this)
  have : (⟨z, hzF⟩ : F) ∈ (adjoinI' k).comap F.val := h ▸ IntermediateField.mem_top
  exact this

/-- A real closed subfield of `ℝ` is algebraically closed in `ℝ`. -/
theorem mem_of_isAlgebraic {x : ℝ} (hx : IsAlgebraic k x) : x ∈ k := by
  have : IsAlgebraic k (algebraMap ℝ ℂ x) := hx.algebraMap
  exact (adjoinI_of_isAlgebraic this).1

end Forward

/-- A real polynomial of odd degree has a real root. -/
theorem exists_real_root {p : Polynomial ℝ} (hp : Odd p.natDegree) : ∃ x, p.IsRoot x := by
  by_contra hcon
  push Not at hcon
  -- otherwise all irreducible factors have degree `2`
  have key : ∀ (n : ℕ) (q : Polynomial ℝ), q.natDegree = n → q ≠ 0 → (∀ x, ¬ q.IsRoot x) →
      Even q.natDegree := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro q hqn hq0 hq
      by_cases hu : IsUnit q
      · rw [Polynomial.natDegree_eq_zero_of_isUnit hu]; exact Even.zero
      · obtain ⟨r, hr, s, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu hq0
        have hr0 := hr.ne_zero
        have hs0 : s ≠ 0 := right_ne_zero_of_mul hq0
        have h1 : r.degree ≠ 1 := fun h => by
          obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one h
          exact hq x (by rw [Polynomial.IsRoot, Polynomial.eval_mul, hx.eq_zero, zero_mul])
        have h3 : 0 < r.natDegree := hr.natDegree_pos
        have h4 : r.natDegree = 2 := by
          have := hr.natDegree_le_two
          have h5 : r.natDegree ≠ 1 := fun h => h1 (by rw [Polynomial.degree_eq_natDegree hr0, h]; rfl)
          omega
        rw [Polynomial.natDegree_mul hr0 hs0] at hqn ⊢
        refine Even.add (by rw [h4]; exact even_two) (ih _ (by omega) s rfl hs0 fun x hx => hq x ?_)
        rw [Polynomial.IsRoot, Polynomial.eval_mul, hx.eq_zero, mul_zero]
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  exact Nat.not_even_iff_odd.2 hp (key _ p rfl hp0 hcon)

/-- A subfield of `ℝ` which is algebraically closed in `ℝ` is real closed. -/
theorem isRealClosed_of_closed (h : ∀ x : ℝ, IsAlgebraic k x → x ∈ k) : IsRealClosed k := by
  refine IsRealClosed.of_linearOrderedField (fun {x} hx => ?_) (fun {f} hf => ?_)
  · have h1 : √(x : ℝ) ∈ k := h _ (IsAlgebraic.of_pow (n := 2) (by norm_num) (by
      rw [Real.sq_sqrt (show (0 : ℝ) ≤ x from hx)]
      exact isAlgebraic_algebraMap (R := k) (A := ℝ) x))
    exact ⟨⟨_, h1⟩, Subtype.ext (Real.mul_self_sqrt (show (0 : ℝ) ≤ x from hx)).symm⟩
  · have hinj := (algebraMap k ℝ).injective
    obtain ⟨x, hx⟩ := exists_real_root (p := f.map (algebraMap k ℝ))
      (by rwa [Polynomial.natDegree_map])
    have hf0 : f ≠ 0 := by rintro rfl; simp at hf
    have hx' : x ∈ k := h x ⟨f, hf0, by
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hx⟩
    refine ⟨⟨x, hx'⟩, hinj ?_⟩
    rw [map_zero, ← hx.eq_zero, Polynomial.eval_map, ← Polynomial.eval₂_hom]
    rfl

/-- **Real closed subfields of `ℝ`**: `k` is real closed iff every real number which is algebraic
over `k` lies in `k`. -/
theorem isRealClosed_iff : IsRealClosed k ↔ ∀ x : ℝ, IsAlgebraic k x → x ∈ k :=
  ⟨fun _ _ h => mem_of_isAlgebraic h, isRealClosed_of_closed⟩

end SemialgMoments.K

end
