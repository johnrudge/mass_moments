module

public import SemialgMoments.K.Special
public import SemialgMoments.Bridge

/-!
# Families of semialgebraic pairs (paper, Proposition 10.2 and Lemma 10.3)

* `SemialgFamily r`: a family `(μ_t, f_t)`, `t ∈ ℝ^r`, given by functions `f_i(t,x)`, `g_i(t,x)` which
  are semialgebraic over the real algebraic numbers.
* `family_interior` (**unconditional**): the set of `t` for which the moments vanish eventually has
  empty interior.
* `VolumeTame r`: the consequence of the theorem of Comte, Lion and Rolin which the paper uses.
  In this file it is a **hypothesis**. It is proved in `New/VolTameMain.lean` (`volumeTame`).
* `lemma_10_1`, `family_ae`: Lemma 10.3 and Proposition 10.2, under `VolumeTame r`.
-/

open MeasureTheory Set Filter Topology Problem26
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Definitions -/

/-- A family of semialgebraic pairs with parameter `t ∈ ℝ^r`: functions of `(t,x) ∈ ℝ^r × ℝ^{N_i}`
which are semialgebraic over the real algebraic numbers, such that every member is a pair. -/
structure SemialgFamily (r : ℕ) where
  /-- number of terms -/
  s : ℕ
  /-- dimensions -/
  N : Fin s → ℕ
  /-- the functions `f_i(t,x)` -/
  f : ∀ i, (Fin (r + N i) → ℝ) → ℂ
  /-- the densities `g_i(t,x)` -/
  g : ∀ i, (Fin (r + N i) → ℝ) → ℂ
  semialg_f : ∀ i, SemialgFun (f i)
  semialg_g : ∀ i, SemialgFun (g i)
  integrable : ∀ (t : Fin r → ℝ) i (m : ℕ),
    Integrable fun x => f i (Fin.append t x) ^ m * g i (Fin.append t x)

namespace SemialgFamily

variable {r : ℕ}

/-- `M_m(t) = ∫ f_t^m dμ_t`. -/
def moment (P : SemialgFamily r) (t : Fin r → ℝ) (m : ℕ) : ℂ :=
  ∑ i, ∫ x, P.f i (Fin.append t x) ^ m * P.g i (Fin.append t x)

/-- `μ_t({f_t ∈ B})`. -/
def mass (P : SemialgFamily r) (t : Fin r → ℝ) (B : Set ℂ) : ℂ :=
  ∑ i, ∫ x in (fun x => P.f i (Fin.append t x)) ⁻¹' B, P.g i (Fin.append t x)

end SemialgFamily

/-- The fibre `A_t = {x : (t,x) ∈ A}`. -/
def fibre {r N : ℕ} (A : Set (Fin (r + N) → ℝ)) (t : Fin r → ℝ) : Set (Fin N → ℝ) :=
  {x | Fin.append t x ∈ A}

/-- For semialgebraic `A, B ⊆ ℝ^r × ℝ^N` and `c ∈ ℝ`, the set of `t` with
`vol A_t, vol B_t < ∞` and `vol A_t - vol B_t = c` is a null set or has an interior point.

This follows from the theorem of Comte, Lion and Rolin (these volumes are polynomials in globally
subanalytic functions of `t` and their logarithms, on a globally subanalytic set) and the
o-minimality of `ℝ_{an,exp}`. A direct proof is `volumeTame` in `New/VolTameMain.lean`. In this file it
is used as a hypothesis. -/
def VolumeTame (r : ℕ) : Prop :=
  ∀ (N : ℕ) (A B : Set (Fin (r + N) → ℝ)), SemialgSet A → SemialgSet B → ∀ c : ℝ,
    let Z := {t : Fin r → ℝ | volume (fibre A t) ≠ ⊤ ∧ volume (fibre B t) ≠ ⊤ ∧
      (volume (fibre A t)).toReal - (volume (fibre B t)).toReal = c}
    volume Z = 0 ∨ (interior Z).Nonempty

/-- The field `𝐤_t` of the real numbers which are algebraic over `ℚ(t₁,…,t_r)`. -/
def paramField {r : ℕ} (t : Fin r → ℝ) : IntermediateField ℚ ℝ :=
  (algebraicClosure (IntermediateField.adjoin ℚ (range t)) ℝ).restrictScalars ℚ

/-- The hypothesis holds trivially for `r = 0`. -/
theorem volumeTame_zero : VolumeTame 0 := fun N A B _ _ c => by
  intro Z
  rcases Z.eq_empty_or_nonempty with h | h
  · left; rw [h, measure_empty]
  · right; rw [Subsingleton.eq_univ_of_nonempty h, interior_univ]; exact univ_nonempty

/-! ## The field `𝐤_t` -/

section Field

variable {r : ℕ} {t : Fin r → ℝ}

theorem mem_paramField {x : ℝ} :
    x ∈ paramField t ↔ IsAlgebraic (IntermediateField.adjoin ℚ (range t)) x := by
  rw [paramField, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem param_mem (i : Fin r) : t i ∈ paramField t := by
  rw [mem_paramField]
  exact isAlgebraic_algebraMap
    (⟨t i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin ℚ (range t))

instance : IsRealClosed (paramField t) := K.isRealClosed_iff.2 fun x hx => by
  rw [mem_paramField]
  let F := IntermediateField.adjoin ℚ (range t)
  have hx' : IsAlgebraic (algebraicClosure F ℝ) x := hx
  have : Algebra.IsAlgebraic F (algebraicClosure F ℝ) := inferInstance
  exact hx'.restrictScalars F

theorem const_of_adjoin {x : ℝ} (hx : x ∈ IntermediateField.adjoin ℚ (range t)) :
    Geo.SA.Const (range t) x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact Geo.SA.of_mem hx
  | algebraMap q => exact Geo.SA.ratCast q
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ hx => exact hx.inv
  | mul x y _ _ hx hy => exact hx.mul hy

theorem const_of_paramField {x : ℝ} (hx : x ∈ paramField t) : Geo.SA.Const (range t) x :=
  Geo.SA.const_of_algebraic (R := IntermediateField.adjoin ℚ (range t))
    (algebraMap (IntermediateField.adjoin ℚ (range t)) ℝ).injective (fun a => const_of_adjoin a.2) (mem_paramField.1 hx)

theorem range_subset_paramField : range t ⊆ (paramField t : Set ℝ) := by
  rintro _ ⟨i, rfl⟩; exact param_mem i

theorem mem_paramField_of_const {x : ℝ} (hx : Geo.SA.Const (range t) x) : x ∈ paramField t := by
  rw [mem_paramField]
  refine Geo.SA.real_algebraic (k := range t) (IntermediateField.adjoin ℚ (range t)) hx ?_
  intro y hy
  exact ⟨⟨y, IntermediateField.subset_adjoin ℚ _ hy⟩, rfl⟩

end Field

/-! ## Parameters as variables -/

section Param

variable {r N : ℕ}

theorem sa_append {k : Set ℝ} {t : Fin r → ℝ} (ht : ∀ i, Geo.SA.Const k (t i)) :
    Geo.SA k (fun x : Fin N → ℝ => (Fin.append t x : Fin (r + N) → ℝ)) := by
  refine Geo.SA.pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]; exact Geo.SA.const (ht i)
  · simp only [Fin.append_right]; exact Geo.SA.self.app i

/-- A set which is semialgebraic with the parameters `t` is a fibre over `t`. -/
theorem exists_fibre {t : Fin r → ℝ} {p : (Fin N → ℝ) → Prop} (hp : Geo.SA (range t) p) :
    ∃ A : Set (Fin (r + N) → ℝ), SemialgSet A ∧ fibre A t = {x | p x} := by
  let e : MvPolynomial (Fin r) ℤ →+* ℝ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) t
  have hq : Geo.SA.QF e p := hp.qf_of_mem (by
    rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, by simp [e]⟩)
  clear hp
  induction hq with
  | pos F =>
    refine ⟨{y | 0 < F.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℝ)
      fun i => y (Fin.castAdd N i)) fun j => y (Fin.natAdd r j)}, ?_, ?_⟩
    · rw [semialgSet_iff]
      simp only [mem_ofPred_eq, MvPolynomial.eval₂_eq', MvPolynomial.coe_eval₂Hom]
      have h0 : Geo.SA ∅ (fun y : Fin (r + N) → ℝ => ∑ d ∈ F.support,
          (∑ d' ∈ (AddMonoidAlgebra.coeff F d).support,
            (Int.castRingHom ℝ) (AddMonoidAlgebra.coeff (AddMonoidAlgebra.coeff F d) d') *
              ∏ i, y (Fin.castAdd N i) ^ d' i) * ∏ i, y (Fin.natAdd r i) ^ d i) := by
        refine Geo.SA.sum fun d _ => Geo.SA.mul (Geo.SA.sum fun d' _ => Geo.SA.mul ?_ ?_) ?_
        · exact Geo.SA.intCast _
        · exact Geo.SA.prod fun i _ => (Geo.SA.self.app _).pow _
        · exact Geo.SA.prod fun i _ => (Geo.SA.self.app _).pow _
      exact Geo.SA.lt Geo.SA.zero h0
    · ext x; simp [fibre, e]
  | and _ _ h1 h2 =>
    obtain ⟨A, hA, hA'⟩ := h1
    obtain ⟨B, hB, hB'⟩ := h2
    refine ⟨A ∩ B, ?_, ?_⟩
    · rw [semialgSet_iff] at *; exact hA.and hB
    · ext x
      have a := Set.ext_iff.1 hA' x; have b := Set.ext_iff.1 hB' x
      simp only [fibre, mem_ofPred_eq, mem_inter_iff] at *
      rw [a, b]
  | not _ h1 =>
    obtain ⟨A, hA, hA'⟩ := h1
    refine ⟨Aᶜ, ?_, ?_⟩
    · rw [semialgSet_iff] at *; exact hA.not
    · ext x
      have a := Set.ext_iff.1 hA' x
      simp only [fibre, mem_ofPred_eq, mem_compl_iff] at *
      rw [a]

end Param

/-! ## Volumes of regions under graphs -/

/-- The region `{(s,x) : 0 < s < h(x)}`. -/
def under {n : ℕ} (h : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | 0 < y 0 ∧ y 0 < h fun i => y i.succ}

theorem volume_under {n : ℕ} {h : (Fin n → ℝ) → ℝ} (hh : Measurable h) :
    volume (under h) = ∫⁻ x, ENNReal.ofReal (h x) := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) := measurePreserving_piFinSuccAbove _ _
  let S : Set (ℝ × (Fin n → ℝ)) := {q | 0 < q.1 ∧ q.1 < h q.2}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst (hh.comp measurable_snd))
  have h1 : under h = e ⁻¹' S := rfl
  rw [h1, he.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
  refine lintegral_congr fun x => ?_
  have h2 : (fun s : ℝ => (s, x)) ⁻¹' S = Ioo 0 (h x) := rfl
  rw [h2, Real.volume_Ioo, sub_zero]

/-- A period over `𝐤_t` is a difference of volumes of fibres over `t`. -/
theorem exists_volumes {r : ℕ} {t : Fin r → ℝ} {c : ℝ} (hc : K.IsPeriod (paramField t) c) :
    ∃ (N : ℕ) (A B : Set (Fin (r + N) → ℝ)), SemialgSet A ∧ SemialgSet B ∧
      volume (fibre A t) ≠ ⊤ ∧ volume (fibre B t) ≠ ⊤ ∧
      (volume (fibre A t)).toReal - (volume (fibre B t)).toReal = c := by
  obtain ⟨n, f, hf, hint⟩ := hc.exists_integrates
  have hf' : Geo.SA (range t) f := hf.change_coeff fun x hx => const_of_paramField hx
  have hr : Geo.SA (range t) (fun x => (f x).re) := hf'.re
  have hi : Integrable fun x => (f x).re := hint.1.re
  have hI : ∫ x, (f x).re = c := by
    have h1 : (∫ x, (f x).re) = (∫ x, f x).re := integral_re hint.1
    rw [h1, hint.2, Complex.ofReal_re]
  have hm : Measurable fun x => (f x).re := by
    refine measurable_of_Ioi fun a => ?_
    have h1 : MeasurableSet {q : Fin (n + 1) → ℝ | q 0 < (f fun i => q i.succ).re} := by
      have h2 : Geo.SA (range t) (fun q : Fin (n + 1) → ℝ => q 0 < (f fun i => q i.succ).re) :=
        (Geo.SA.self.app 0).lt (hr.comp (Geo.SA.pi fun i => Geo.SA.self.app _))
      exact h2.qf.measurableSet
    have h3 : Measurable fun x : Fin n → ℝ => (Fin.cons a x : Fin (n + 1) → ℝ) := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; exact measurable_const
      · simp only [Fin.cons_succ]; exact measurable_pi_apply i
    simpa [preimage] using h3 h1
  have hu : ∀ h : (Fin n → ℝ) → ℝ, Geo.SA (range t) h →
      Geo.SA (range t) (fun y => y ∈ under h) := fun h hh => by
    have h1 : Geo.SA (range t) (fun y : Fin (n + 1) → ℝ => h fun i => y i.succ) :=
      hh.comp (Geo.SA.pi fun i => Geo.SA.self.app _)
    exact (Geo.SA.zero.lt (Geo.SA.self.app 0)).and ((Geo.SA.self.app 0).lt h1)
  obtain ⟨A, hA, hA'⟩ := exists_fibre (hu _ hr)
  obtain ⟨B, hB, hB'⟩ := exists_fibre (hu _ hr.neg)
  have eA : volume (fibre A t) = ∫⁻ x, ENNReal.ofReal (f x).re := by
    rw [hA']; exact volume_under hm
  have eB : volume (fibre B t) = ∫⁻ x, ENNReal.ofReal (-(f x).re) := by
    rw [hB']; exact volume_under hm.neg
  refine ⟨n + 1, A, B, hA, hB, ?_, ?_, ?_⟩
  · rw [eA]; exact hi.lintegral_lt_top.ne
  · rw [eB]; exact hi.neg.lintegral_lt_top.ne
  · rw [eA, eB, ← hI, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]

/-! ## Members with algebraic parameters -/

section Members

variable {r : ℕ} (P : SemialgFamily r)

/-- The pair `(μ_t, f_t)` over a field which contains the `t_i`. -/
def SemialgFamily.toPair (k : IntermediateField ℚ ℝ) (t : Fin r → ℝ) (ht : ∀ i, t i ∈ k) :
    K.SemialgPair k where
  r := P.s
  N := P.N
  f i x := P.f i (Fin.append t x)
  g i x := P.g i (Fin.append t x)
  semialg_f i := K.semialgFun_iff.2
    ((semialgFun_iff.1 (P.semialg_f i)).of_empty.comp (sa_append fun j => Geo.SA.of_mem (ht j)))
  semialg_g i := K.semialgFun_iff.2
    ((semialgFun_iff.1 (P.semialg_g i)).of_empty.comp (sa_append fun j => Geo.SA.of_mem (ht j)))
  integrable i m := P.integrable t i m

theorem mass_mem {t : Fin r → ℝ} (hs : SemialgFun fun t => P.mass t {0}ᶜ) :
    P.mass t {0}ᶜ ∈ K.adjoinI (paramField t) := by
  have h : Geo.SA.Const (range t) (P.mass t {0}ᶜ) :=
    Geo.SA.const_image (f := fun t => P.mass t {0}ᶜ) (semialgFun_iff.1 hs).of_empty
      (x := t) (Geo.SA.pi fun i => Geo.SA.of_mem (mem_range_self i))
  exact ⟨mem_paramField_of_const h.re, mem_paramField_of_const h.im⟩

/-- If `1/π ∉ 𝒫_{𝐤_t}` and the mass of `{f_t ≠ 0}` is not zero, the moments at `t` do not vanish
eventually. -/
theorem not_vanish_of {t : Fin r → ℝ} (hs : SemialgFun fun t => P.mass t {0}ᶜ)
    (hpi : (Real.pi : ℂ)⁻¹ ∉ K.periodRing (paramField t)) (h0 : P.mass t {0}ᶜ ≠ 0) :
    ¬ ∃ m₀, ∀ m ≥ m₀, P.moment t m = 0 := fun ⟨m₀, h⟩ => by
  obtain ⟨m, hm, hne⟩ := K.cor_1_3 hpi (P.toPair (paramField t) t param_mem) h0 (mass_mem P hs) m₀
  exact hne (h m hm)

theorem inv_pi_not_mem_of_algebraic {t : Fin r → ℝ} (ht : ∀ i, IsAlgebraic ℚ (t i)) :
    (Real.pi : ℂ)⁻¹ ∉ K.periodRing (paramField t) := by
  have h : paramField t = KZ.RealAlg := by
    ext x
    constructor
    · intro hx
      exact K.mem_realAlg.2 (Geo.SA.const_real_empty_iff.1
        ((const_of_paramField hx).change_coeff (by rintro _ ⟨i, rfl⟩; exact Geo.SA.real_alg (ht i))))
    · intro hx; exact K.realAlg_le _ hx
  rw [h]; exact K.inv_pi_not_mem_realAlg

/-- At algebraic parameters with non-zero mass the moments do not vanish eventually. -/
theorem family_algebraic {t : Fin r → ℝ} (ht : ∀ i, IsAlgebraic ℚ (t i))
    (hs : SemialgFun fun t => P.mass t {0}ᶜ) (h0 : P.mass t {0}ᶜ ≠ 0) :
    ¬ ∃ m₀, ∀ m ≥ m₀, P.moment t m = 0 :=
  not_vanish_of P hs (inv_pi_not_mem_of_algebraic ht) h0

/-- **Proposition 10.2, weak form (unconditional).** If the mass of `{f_t ≠ 0}` is a semialgebraic
function of `t` which is not zero for almost every `t`, then the set of `t` for which the moments
vanish eventually has empty interior. -/
theorem family_interior (hs : SemialgFun fun t => P.mass t {0}ᶜ)
    (h0 : ∀ᵐ t : Fin r → ℝ, P.mass t {0}ᶜ ≠ 0) :
    interior {t | ∃ m₀, ∀ m ≥ m₀, P.moment t m = 0} = ∅ := by
  by_contra hne
  obtain ⟨t₁, ht₁⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨V, hV, hVsub, hVopen, hVsa⟩ := Geo.SA.exists_open ∅ (isOpen_interior.mem_nhds ht₁)
  have hsa : Geo.SA ∅ (fun t : Fin r → ℝ => t ∈ V ∧ P.mass t {0}ᶜ ≠ 0) :=
    hVsa.and ((semialgFun_iff.1 hs).eq Geo.SA.zero).not
  have hVo : ∃ t, t ∈ V ∧ P.mass t {0}ᶜ ≠ 0 := by
    obtain ⟨t, h1, h2⟩ := (Measure.dense_of_ae h0).inter_open_nonempty V hVopen ⟨t₁, hV⟩
    exact ⟨t, h1, h2⟩
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := hsa.point hVo
  have h4 : t ∈ {t | ∃ m₀, ∀ m ≥ m₀, P.moment t m = 0} := interior_subset (hVsub h1)
  exact family_algebraic P (fun i => Geo.SA.const_real_empty_iff.1 (Geo.SA.app h3 i)) hs h2 h4

end Members

/-! ## Almost every parameter -/

instance : Countable KZ.RealAlg := by
  have := Algebra.IsAlgebraic.cardinalMk_le_max ℚ KZ.RealAlg
  exact Cardinal.mk_le_aleph0_iff.1 (this.trans (by simp))

/-- The volume of a fibre over `t` is a period over `𝐤_t`. -/
theorem volume_fibre_mem {r N : ℕ} {t : Fin r → ℝ} {A : Set (Fin (r + N) → ℝ)} (hA : SemialgSet A)
    (hv : volume (fibre A t) ≠ ⊤) :
    ((volume (fibre A t)).toReal : ℂ) ∈ K.periodRing (paramField t) := by
  classical
  have h1 : Geo.SA (paramField t : Set ℝ) (fun x => x ∈ fibre A t) :=
    (semialgSet_iff.1 hA).of_empty.comp (sa_append fun j => Geo.SA.of_mem (param_mem j))
  have hm : MeasurableSet (fibre A t) := h1.qf.measurableSet
  have h2 : Geo.SA (paramField t : Set ℝ) ((fibre A t).indicator fun _ => (1 : ℂ)) :=
    Geo.SA.ite h1 Geo.SA.one Geo.SA.zero
  have h3 : Integrable ((fibre A t).indicator fun _ => (1 : ℂ)) :=
    (integrable_indicator_iff hm).2 (integrableOn_const hv)
  have h4 := K.integral_mem_periodRing h2 h3
  rw [integral_indicator hm, setIntegral_const] at h4
  simpa [Measure.real] using h4

/-- **Lemma 10.3**, under the hypothesis `VolumeTame r`. -/
theorem lemma_10_1 {r : ℕ} (hV : VolumeTame r) :
    ∀ᵐ t : Fin r → ℝ, (Real.pi : ℂ)⁻¹ ∉ K.periodRing (paramField t) := by
  let Z : (Σ N : ℕ, List (List (MvPolynomial (Fin (r + N)) KZ.RealAlg × Bool)) ×
      List (List (MvPolynomial (Fin (r + N)) KZ.RealAlg × Bool))) → Set (Fin r → ℝ) := fun q =>
    {t | volume (fibre (KZ.Domain q.2.1) t) ≠ ⊤ ∧ volume (fibre (KZ.Domain q.2.2) t) ≠ ⊤ ∧
      (volume (fibre (KZ.Domain q.2.1) t)).toReal - (volume (fibre (KZ.Domain q.2.2) t)).toReal =
        Real.pi⁻¹}
  have hZ : ∀ q, volume (Z q) = 0 := fun ⟨N, a, b⟩ => by
    refine (hV N (KZ.Domain a) (KZ.Domain b) ⟨a, rfl⟩ ⟨b, rfl⟩ Real.pi⁻¹).resolve_right ?_
    rintro ⟨t₁, ht₁⟩
    -- an algebraic point of the interior
    obtain ⟨t, ht, hta⟩ := (Geo.SA.dense_const ∅ (Fin r → ℝ)).inter_open_nonempty _
      isOpen_interior ⟨t₁, ht₁⟩
    have h1 := interior_subset ht
    have hta' : ∀ i, IsAlgebraic ℚ (t i) := fun i =>
      Geo.SA.const_real_empty_iff.1 (Geo.SA.app hta i)
    refine inv_pi_not_mem_of_algebraic hta' ?_
    have h2 := sub_mem (volume_fibre_mem (t := t) ⟨a, rfl⟩ h1.1) (volume_fibre_mem ⟨b, rfl⟩ h1.2.1)
    rw [← Complex.ofReal_sub, h1.2.2, Complex.ofReal_inv] at h2
    exact h2
  have hcount : volume (⋃ q, Z q) = 0 := measure_iUnion_null hZ
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) hcount
  rw [mem_ofPred_eq, not_not, K.mem_periodRing_iff] at ht
  have h1 : ((Real.pi : ℂ)⁻¹).re = Real.pi⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [h1] at ht
  obtain ⟨N, A, B, ⟨a, rfl⟩, ⟨b, rfl⟩, h⟩ := exists_volumes ht.1
  exact mem_iUnion.2 ⟨⟨N, a, b⟩, h⟩

/-- **Proposition 10.2**, under the hypothesis `VolumeTame r`. -/
theorem family_ae {r : ℕ} (hV : VolumeTame r) (P : SemialgFamily r)
    (hs : SemialgFun fun t => P.mass t {0}ᶜ) (h0 : ∀ᵐ t : Fin r → ℝ, P.mass t {0}ᶜ ≠ 0) :
    ∀ᵐ t : Fin r → ℝ, ¬ ∃ m₀, ∀ m ≥ m₀, P.moment t m = 0 := by
  filter_upwards [lemma_10_1 hV, h0] with t h1 h2 using not_vanish_of P hs h1 h2

end SemialgMoments

end
