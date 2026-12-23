module

public import SemialgMoments.K.Defs
public import Problem26.ThmZ.Statement
public import Problem26.ThmZ.Main
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring

/-!
# The trusted definitions and the definability calculus

For every subfield `k ⊆ ℝ` (real closed or not):
* `semialgSet_iff : SemialgSet k A ↔ Geo.SA k (· ∈ A)`; `semialgFun_iff : SemialgFun k f ↔ Geo.SA k f`;
* `isPeriod_integral`: integrals of functions which are semialgebraic over `k` are periods over `k`
  (one more variable makes the integrand rational);
* `integral_mem_periodRing`: the same for complex integrands;
* `exists_integrates`: every element of `periodRing k` is such an integral.
-/

open MeasureTheory Set Problem26.ThmZ
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.K

/-! ## The bridge to the definability calculus -/

namespace SemialgSet

variable {k : IntermediateField ℚ ℝ} {n : ℕ} {A B : Set (Fin n → ℝ)}

theorem empty : SemialgSet k (∅ : Set (Fin n → ℝ)) := ⟨[], by simp⟩

theorem univ : SemialgSet k (Set.univ : Set (Fin n → ℝ)) := ⟨[[]], by simp⟩

theorem union (hA : SemialgSet k A) (hB : SemialgSet k B) : SemialgSet k (A ∪ B) := by
  obtain ⟨R, rfl⟩ := hA
  obtain ⟨S, rfl⟩ := hB
  refine ⟨R ++ S, ?_⟩
  ext x
  simp only [mem_union, mem_iUnion, List.mem_append, exists_prop, mem_ofPred_eq]
  constructor
  · rintro (⟨c, h, h'⟩ | ⟨c, h, h'⟩)
    exacts [⟨c, .inl h, h'⟩, ⟨c, .inr h, h'⟩]
  · rintro ⟨c, h | h, h'⟩
    exacts [.inl ⟨c, h, h'⟩, .inr ⟨c, h, h'⟩]

theorem inter (hA : SemialgSet k A) (hB : SemialgSet k B) : SemialgSet k (A ∩ B) := by
  obtain ⟨R, rfl⟩ := hA
  obtain ⟨S, rfl⟩ := hB
  refine ⟨R.flatMap fun c => S.map fun d => c ++ d, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, List.mem_flatMap, List.mem_map, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨c, h, h'⟩, ⟨d, k, k'⟩⟩
    exact ⟨_, ⟨c, h, d, k, rfl⟩, fun t ht => (List.mem_append.1 ht).elim (h' t) (k' t)⟩
  · rintro ⟨_, ⟨c, h, d, k, rfl⟩, h'⟩
    exact ⟨⟨c, h, fun t ht => h' t (List.mem_append_left _ ht)⟩,
      ⟨d, k, fun t ht => h' t (List.mem_append_right _ ht)⟩⟩

theorem sign (t : MvPolynomial (Fin n) k × Bool) : SemialgSet k {x | SignCond k x t} :=
  ⟨[[t]], by
    ext x
    simp only [List.mem_singleton, iUnion_iUnion_eq_left, forall_eq]⟩

theorem compl (hA : SemialgSet k A) : SemialgSet k Aᶜ := by
  obtain ⟨R, rfl⟩ := hA
  have hc : ∀ c : List (MvPolynomial (Fin n) k × Bool),
      SemialgSet k {x | ∀ t ∈ c, SignCond k x t}ᶜ := by
    intro c
    induction c with
    | nil => simpa using empty (n := n)
    | cons t c ih =>
      convert (sign (t.1, !t.2)).union ih using 1
      ext x
      have : SignCond k x (t.1, !t.2) ↔ ¬ SignCond k x t := by
        rcases t with ⟨p, _ | _⟩ <;> simp [SignCond]
      simp only [mem_compl_iff, mem_ofPred_eq, List.forall_mem_cons, mem_union, this]
      tauto
  induction R with
  | nil => simpa using univ (n := n)
  | cons c R ih =>
    convert (hc c).inter ih using 1
    ext x
    simp only [mem_compl_iff, mem_iUnion, List.mem_cons, exists_prop, mem_ofPred_eq, mem_inter_iff]
    constructor
    · exact fun h => ⟨fun h' => h ⟨c, .inl rfl, h'⟩, fun ⟨d, hd, h'⟩ => h ⟨d, .inr hd, h'⟩⟩
    · rintro ⟨h1, h2⟩ ⟨d, rfl | hd, h'⟩
      exacts [h1 h', h2 ⟨d, hd, h'⟩]

end SemialgSet

theorem semialgSet_iff {k : IntermediateField ℚ ℝ} {n : ℕ} {A : Set (Fin n → ℝ)} :
    SemialgSet k A ↔ Geo.SA (k : Set ℝ) (fun x => x ∈ A) := by
  constructor
  · rintro ⟨region, rfl⟩
    have hs : ∀ t : MvPolynomial (Fin n) k × Bool, Geo.SA (k : Set ℝ) (fun x => SignCond k x t) := by
      rintro ⟨p, b⟩
      have hp : Geo.SA (k : Set ℝ) (fun x : Fin n → ℝ => MvPolynomial.aeval x p) :=
        Geo.SA.mv_aeval p Geo.SA.self fun c => Geo.SA.of_mem (AddMonoidAlgebra.coeff p c).2
      cases b
      · simp only [SignCond]; sadef
      · simp only [SignCond]; sadef
    have hc : ∀ c : List (MvPolynomial (Fin n) k × Bool),
        Geo.SA (k : Set ℝ) (fun x => ∀ t ∈ c, SignCond k x t) := by
      intro c
      induction c with
      | nil => simp only [List.not_mem_nil, false_imp_iff, implies_true]; exact Geo.SA.prop_const
      | cons t c ih => simp only [List.forall_mem_cons]; exact (hs t).and ih
    induction region with
    | nil => simp only [List.not_mem_nil, iUnion_false, iUnion_empty, mem_empty_iff_false]
             exact Geo.SA.prop_const
    | cons c R ih =>
      refine ((hc c).or ih).congr' fun x => ?_
      simp only [mem_iUnion, List.mem_cons, exists_prop, mem_ofPred_eq, exists_eq_or_imp]
  · intro h
    have h' := h.qf_of_mem (e := algebraMap k ℝ) fun x hx => ⟨⟨x, hx⟩, rfl⟩
    suffices H : ∀ p : (Fin n → ℝ) → Prop, Geo.SA.QF (algebraMap k ℝ) p → SemialgSet k {x | p x} from
      H _ h'
    intro p hp
    induction hp with
    | pos f =>
      convert SemialgSet.sign (f, true) using 1
      ext x; simp [SignCond, MvPolynomial.aeval_def]
    | and _ _ ih ij => exact ih.inter ij
    | not _ ih => exact ih.compl

theorem semialgFun_iff {k : IntermediateField ℚ ℝ} {n : ℕ} {f : (Fin n → ℝ) → ℂ} : SemialgFun k f ↔ Geo.SA (k : Set ℝ) f := by
  unfold SemialgFun
  rw [semialgSet_iff]
  constructor
  · intro h
    rw [Geo.SA.graph_iff]
    let T : (Fin n → ℝ) × ℂ → (Fin (n + 2) → ℝ) := fun p =>
      Fin.append p.1 ![p.2.re, p.2.im]
    have hT : Geo.SA (k : Set ℝ) T := by
      refine Geo.SA.pi fun i => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]; sadef
      · simp only [Fin.append_right]
        fin_cases i
        · simp; sadef
        · simp; sadef
    have h2 := h.comp hT
    refine h2.congr fun p => ?_
    simp [T, Complex.ext_iff, eq_comm]
  · intro h
    have h1 : Geo.SA (k : Set ℝ) (fun y : Fin (n + 2) → ℝ => f fun i => y (Fin.castAdd 2 i)) :=
      h.comp (Geo.SA.pi fun i => Geo.SA.self.app _)
    simp only [mem_ofPred_eq]
    sadef

/-! ## Periods -/

section Periods

variable {k : IntermediateField ℚ ℝ}

open OAI.NumberTheory.Transcendence.KZ (signedRegion signedRegion_integral Integrates tensorF massF
  addF Space)

/-- The integral of a real function which is semialgebraic over `k` is a period over `k`. -/
theorem isPeriod_integral {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Geo.SA (k : Set ℝ) f)
    (hi : Integrable f) : IsPeriod k (∫ x, f x) := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) := measurePreserving_piFinSuccAbove _ _
  have hesa : Geo.SA (k : Set ℝ) e :=
    (Geo.SA.self.app _).prod_mk (Geo.SA.pi fun _ => Geo.SA.self.app _)
  have h : Geo.SA (k : Set ℝ) (fun x => x ∈ e ⁻¹' signedRegion f) := by
    simp only [signedRegion, mem_preimage, mem_ofPred_eq, mem_Ioc]
    sadef
  have hms : MeasurableSet (e ⁻¹' signedRegion f) := h.qf.measurableSet
  have hm : MeasurableSet (signedRegion f) := e.measurableSet_preimage.mp hms
  let g := (signedRegion f).indicator (fun p => 2 * p.1)
  have hPf : (fun x : Fin (n + 1) → ℝ => MvPolynomial.aeval x (2 * MvPolynomial.X 0 :
      MvPolynomial (Fin (n + 1)) k) / MvPolynomial.aeval x (1 : MvPolynomial (Fin (n + 1)) k)) =
      fun x => 2 * x 0 := by
    ext x; simp
  have hPg : (e ⁻¹' signedRegion f).indicator (fun x : Fin (n + 1) → ℝ => 2 * x 0) = g ∘ e := rfl
  refine ⟨n + 1, e ⁻¹' signedRegion f, 2 * MvPolynomial.X 0, 1, semialgSet_iff.2 h, one_ne_zero,
    ?_, ?_⟩
  · rw [hPf, ← integrable_indicator_iff hms, hPg, he.integrable_comp_emb e.measurableEmbedding]
    exact (signedRegion_integral hi hm).1
  · rw [hPf, ← integral_indicator hms, hPg]
    exact (he.integral_comp e.measurableEmbedding g).trans (signedRegion_integral hi hm).2

theorem IsPeriod.mem {x : ℝ} (hx : IsPeriod k x) : (x : ℂ) ∈ periodRing k :=
  Algebra.subset_adjoin ⟨x, hx, rfl⟩

theorem mem_periodRing_of_mem {z : ℂ} (hz : z ∈ adjoinI k) : z ∈ periodRing k :=
  (periodRing k).algebraMap_mem (⟨z, hz⟩ : adjoinI k)

theorem I_mem_adjoinI : Complex.I ∈ adjoinI k :=
  ⟨by simp, by simp⟩

theorem mem_periodRing_of_parts {z : ℂ} (hr : IsPeriod k z.re) (hi : IsPeriod k z.im) :
    z ∈ periodRing k := by
  rw [← Complex.re_add_im z]
  exact add_mem hr.mem (mul_mem hi.mem (mem_periodRing_of_mem I_mem_adjoinI))

theorem isPeriod_parts {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : Geo.SA (k : Set ℝ) f)
    (hi : Integrable f) : IsPeriod k (∫ x, f x).re ∧ IsPeriod k (∫ x, f x).im := by
  have h1 : (∫ x, (f x).re) = (∫ x, f x).re := integral_re hi
  have h2 : (∫ x, (f x).im) = (∫ x, f x).im := integral_im hi
  rw [← h1, ← h2]
  exact ⟨isPeriod_integral hf.re hi.re, isPeriod_integral hf.im hi.im⟩

/-- The integral of a complex function which is semialgebraic over `k` lies in `𝒫_k`. -/
theorem integral_mem_periodRing {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : Geo.SA (k : Set ℝ) f)
    (hi : Integrable f) : (∫ x, f x) ∈ periodRing k :=
  mem_periodRing_of_parts (isPeriod_parts hf hi).1 (isPeriod_parts hf hi).2

theorem const_adjoinI {z : ℂ} (hz : z ∈ adjoinI k) : Geo.SA.Const (k : Set ℝ) z :=
  Geo.SA.complex_mk (Geo.SA.of_mem hz.1) (Geo.SA.of_mem hz.2)

theorem IsPeriod.exists_integrates {x : ℝ} (hx : IsPeriod k x) :
    ∃ (n : ℕ) (f : (Fin n → ℝ) → ℂ), Geo.SA (k : Set ℝ) f ∧ Integrates f x := by
  obtain ⟨n, A, P, Q, hA, -, hint, rfl⟩ := hx
  have hsa := semialgSet_iff.1 hA
  have hp : ∀ q : MvPolynomial (Fin n) k,
      Geo.SA (k : Set ℝ) (fun x : Fin n → ℝ => MvPolynomial.aeval x q) := fun q =>
    Geo.SA.mv_aeval q Geo.SA.self fun c => Geo.SA.of_mem (AddMonoidAlgebra.coeff q c).2
  have h1 := hp P
  have h2 := hp Q
  have hm : MeasurableSet A := hsa.qf.measurableSet
  classical
  have h3 : Geo.SA (k : Set ℝ)
      (A.indicator fun x => MvPolynomial.aeval x P / MvPolynomial.aeval x Q) := by
    unfold indicator; sadef
  refine ⟨n, _, h3.ofReal, ?_⟩
  rw [← integral_indicator hm]
  exact Integrates.real ((integrable_indicator_iff hm).2 hint)

/-- Every element of `𝒫_k` is the integral of a function which is semialgebraic over `k`. -/
theorem exists_integrates {z : ℂ} (hz : z ∈ periodRing k) :
    ∃ (n : ℕ) (f : (Fin n → ℝ) → ℂ), Geo.SA (k : Set ℝ) f ∧ Integrates f z := by
  unfold periodRing at hz
  have hmass : ∀ n, Geo.SA (k : Set ℝ) (massF n) := fun n => (KZ.mass_sa n).of_empty
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact IsPeriod.exists_integrates hx
  | algebraMap z =>
    exact ⟨_, _, (Geo.SA.const (const_adjoinI z.2)).mul (hmass 0), Integrates.scalar _ _⟩
  | add _ _ _ _ ih ij =>
    obtain ⟨n, f, hf, hi⟩ := ih
    obtain ⟨m, g, hg, hj⟩ := ij
    have h1 := hmass n
    have h2 := hmass m
    exact ⟨_, _, by unfold addF tensorF; sadef, hi.add hj⟩
  | mul _ _ _ _ ih ij =>
    obtain ⟨n, f, hf, hi⟩ := ih
    obtain ⟨m, g, hg, hj⟩ := ij
    exact ⟨_, _, by unfold tensorF; sadef, hi.tensor hj⟩

/-- `z ∈ 𝒫_k` iff its real and imaginary parts are single absolutely convergent integrals. -/
theorem mem_periodRing_iff {z : ℂ} :
    z ∈ periodRing k ↔ IsPeriod k z.re ∧ IsPeriod k z.im :=
  ⟨fun hz => by
    obtain ⟨_, _, hf, h⟩ := exists_integrates hz
    rw [← h.2]; exact isPeriod_parts hf h.1, fun h => mem_periodRing_of_parts h.1 h.2⟩

/-- `𝒫 ⊆ 𝒫_k`. -/
theorem periodRing_qbar_le {z : ℂ} (hz : z ∈ Problem26.KZ.periodRing) : z ∈ periodRing k := by
  rw [P26ThmZBridge.periodRing_eq] at hz
  obtain ⟨n, f, hf, h⟩ := KZ.exists_integrates hz
  rw [← h.2]; exact integral_mem_periodRing hf.of_empty h.1

theorem pi_mem_periodRing : (Real.pi : ℂ) ∈ periodRing k :=
  periodRing_qbar_le Problem26.KZ.pi_mem_periodRing

end Periods

end SemialgMoments.K

end
