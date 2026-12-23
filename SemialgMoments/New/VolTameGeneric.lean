module

public import SemialgMoments.New.Fam

/-!
# Generic parameters

`t₀ ∈ ℝ^r` is *generic* if every condition on `t` which is semialgebraic over `∅` and holds at `t₀`
holds near `t₀`. Almost every point is generic. A predicate or function which is semialgebraic over
`{t₀,₁, …, t₀,ᵣ}` is the specialisation at `t₀` of one which is semialgebraic over `∅`.

* `ae_generic`
* `spread_pred`, `spread_fun`
* `Generic.continuousAt`, `Generic.joint`: continuity at generic parameters.
-/

open MeasureTheory Set Filter Topology Problem26
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo

@[expose] public section
noncomputable section

namespace SemialgMoments.VolTame

variable {r : ℕ}

/-- Every condition semialgebraic over `∅` which holds at `t₀` holds near `t₀`. -/
def Generic (t₀ : Fin r → ℝ) : Prop :=
  ∀ p : (Fin r → ℝ) → Prop, SA ∅ p → p t₀ → ∀ᶠ t in 𝓝 t₀, p t

theorem ae_generic : ∀ᵐ t : Fin r → ℝ, Generic t := by
  let S : List (List (MvPolynomial (Fin r) KZ.RealAlg × Bool)) → Set (Fin r → ℝ) := fun a =>
    KZ.Domain a \ interior (KZ.Domain a)
  have hS : ∀ a, volume (S a) = 0 := fun a => by
    have h1 : SA ∅ (fun t => t ∈ KZ.Domain a) := semialgSet_iff.1 ⟨a, rfl⟩
    have h2 : SA ∅ (fun t : Fin r → ℝ => t ∈ S a) := by
      have h3 : SA ∅ (fun t : Fin r → ℝ => t ∈ KZ.Domain a ∧
          ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ y : Fin r → ℝ, dist y t < ε → y ∈ KZ.Domain a) := by sadef
      refine h3.congr' fun t => ?_
      have h4 : t ∈ interior (KZ.Domain a) ↔ ∃ ε : ℝ, 0 < ε ∧
          ∀ y : Fin r → ℝ, dist y t < ε → y ∈ KZ.Domain a := by
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]; rfl
      rw [← h4]; rfl
    refine (h2.qf_empty (algebraMap ℚ ℝ)).volume_zero_of_interior_empty (algebraMap ℚ ℝ).injective ?_
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    exact (interior_subset hx).2 (interior_mono sdiff_subset hx)
  have hU : volume (⋃ a, S a) = 0 := measure_iUnion_null hS
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) hU
  simp only [mem_ofPred_eq, Generic, not_forall] at ht
  obtain ⟨p, hp, hpt, hn⟩ := ht
  obtain ⟨a, ha⟩ := semialgSet_iff.2 (show SA ∅ (fun t => t ∈ {t | p t}) from hp)
  refine mem_iUnion.2 ⟨a, ?_, fun h => hn ?_⟩
  · rw [← ha]; exact hpt
  · rw [← ha] at h; exact mem_interior_iff_mem_nhds.1 h

variable {t₀ : Fin r → ℝ}

theorem spread_raw {Y : Type} [SACoord Y] {p : Y → Prop} (hp : SA.Raw (range t₀) p) :
    ∃ P : (Fin r → ℝ) → Y → Prop, SA ∅ (fun q : (Fin r → ℝ) × Y => P q.1 q.2) ∧
      ∀ y, P t₀ y ↔ p y := by
  induction hp with
  | @atom X _ s a b c hs ha hb hc =>
    have ha' : SA ∅ a := SA.of_coord ha
    have hb' : SA ∅ b := SA.of_coord hb
    have hc' : SA ∅ c := SA.of_coord hc
    cases hs with
    | eq => exact ⟨fun _ x => a x = b x, by sadef, fun _ => Iff.rfl⟩
    | lt => exact ⟨fun _ x => a x < b x, by sadef, fun _ => Iff.rfl⟩
    | add => exact ⟨fun _ x => a x + b x = c x, by sadef, fun _ => Iff.rfl⟩
    | mul => exact ⟨fun _ x => a x * b x = c x, by sadef, fun _ => Iff.rfl⟩
    | zero => exact ⟨fun _ x => a x = 0, by sadef, fun _ => Iff.rfl⟩
    | one => exact ⟨fun _ x => a x = 1, by sadef, fun _ => Iff.rfl⟩
    | param t h =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨fun t x => a x = t i, by sadef, fun _ => Iff.rfl⟩
  | and _ _ h1 h2 =>
    obtain ⟨P, hP, hP'⟩ := h1
    obtain ⟨Q, hQ, hQ'⟩ := h2
    exact ⟨fun t x => P t x ∧ Q t x, hP.and hQ, fun y => and_congr (hP' y) (hQ' y)⟩
  | not _ h1 =>
    obtain ⟨P, hP, hP'⟩ := h1
    exact ⟨fun t x => ¬ P t x, hP.not, fun y => not_congr (hP' y)⟩
  | ex _ h1 =>
    obtain ⟨P, hP, hP'⟩ := h1
    refine ⟨fun t x => ∃ y : ℝ, P t (x, y), ?_, fun x => exists_congr fun y => hP' _⟩
    refine SA.ex (Y := ℝ) (p := fun (q : (Fin r → ℝ) × _) (y : ℝ) => P q.1 (q.2, y)) ?_
    exact hP.comp (f := fun q : ((Fin r → ℝ) × _) × ℝ => (q.1.1, (q.1.2, q.2))) (by sadef)

/-- A predicate with parameters `t₀` is a member of a family over `∅`. -/
theorem spread_pred {Y : Type} [SACoord Y] {p : Y → Prop} (hp : SA (range t₀) p) :
    ∃ P : (Fin r → ℝ) → Y → Prop, SA ∅ (fun q : (Fin r → ℝ) × Y => P q.1 q.2) ∧
      ∀ y, P t₀ y ↔ p y := spread_raw hp.raw

/-- A function with parameters `t₀` is a member of a family over `∅`. -/
theorem spread_fun {Y Z : Type} [SACoord Y] [SACoord Z] [SAObject ∅ Z] [Nonempty Z] {f : Y → Z}
    (hf : SA (range t₀) f) :
    ∃ F : (Fin r → ℝ) → Y → Z, SA ∅ (fun q : (Fin r → ℝ) × Y => F q.1 q.2) ∧
      ∀ y, F t₀ y = f y := by
  classical
  have : SAObject (range t₀) Z := SAObject.mono (k := ∅) inferInstance (empty_subset _)
  obtain ⟨z₀, hz₀⟩ := SA.nonempty_const ∅ Z
  have hg : SA (range t₀) (fun q : Y × Z => f q.1 = q.2) := SA.graph_iff.1 hf
  obtain ⟨P, hP, hP'⟩ := spread_pred hg
  let F : (Fin r → ℝ) → Y → Z := fun t y => if h : ∃! z, P t (y, z) then h.choose else z₀
  have hz₀' : ∀ {X : Type} [SACoord X], SA ∅ (fun _ : X => z₀) := SA.const hz₀
  have hP2 : SA ∅ (fun q : ((Fin r → ℝ) × Y) × Z => P q.1.1 (q.1.2, q.2)) :=
    hP.comp (f := fun q : ((Fin r → ℝ) × Y) × Z => (q.1.1, (q.1.2, q.2))) (by sadef)
  have hP3 : SA ∅ (fun q : (((Fin r → ℝ) × Y) × Z) × Z => P q.1.1.1 (q.1.1.2, q.2)) :=
    hP2.comp (f := fun q : (((Fin r → ℝ) × Y) × Z) × Z => (q.1.1, q.2)) (by sadef)
  have hU : SA ∅ (fun q : (Fin r → ℝ) × Y => ∃! z, P q.1 (q.2, z)) := by
    unfold ExistsUnique
    refine SA.ex (Y := Z) (p := fun (q : (Fin r → ℝ) × Y) (z : Z) => P q.1 (q.2, z) ∧ ∀ y, P q.1 (q.2, y) → y = z) ?_
    refine hP2.and (SA.all (Y := Z) (p := fun (q : ((Fin r → ℝ) × Y) × Z) (y : Z) => P q.1.1 (q.1.2, y) → y = q.2) ?_)
    exact hP3.imp (SA.self.snd.eq SA.self.fst.snd)
  refine ⟨F, ?_, fun y => ?_⟩
  · refine SA.of_unique (p := fun q z => (∃! z, P q.1 (q.2, z)) ∧ P q.1 (q.2, z) ∨
      (¬ ∃! z, P q.1 (q.2, z)) ∧ z = z₀) ?_ ?_ ?_
    · have hU' : SA ∅ (fun q : ((Fin r → ℝ) × Y) × Z => ∃! z, P q.1.1 (q.1.2, z)) :=
        hU.comp (f := fun q : ((Fin r → ℝ) × Y) × Z => q.1) SA.self.fst
      exact (hU'.and hP2).or (hU'.not.and (SA.self.snd.eq hz₀'))
    · rintro ⟨t, y⟩
      by_cases h : ∃! z, P t (y, z)
      · left; refine ⟨h, ?_⟩; simp only [F, dite_eq_left h]; exact h.choose_spec.1
      · right; exact ⟨h, by simp only [F, dite_eq_right h]⟩
    · rintro ⟨t, y⟩ z (⟨h, h'⟩ | ⟨h, h'⟩)
      · simp only [F, dite_eq_left h]; exact (h.choose_spec.2 z h').symm
      · simp only [F, dite_eq_right h]; exact h'.symm
  · have h : ∃! z, P t₀ (y, z) := ⟨f y, (hP' _).2 rfl, fun z hz => ((hP' _).1 hz).symm⟩
    simp only [F, dite_eq_left h]
    exact ((hP' _).1 h.choose_spec.1).symm

theorem spread_const {Z : Type} [SACoord Z] [SAObject ∅ Z] [Nonempty Z] {z : Z}
    (hz : SA.Const (range t₀) z) : ∃ γ : (Fin r → ℝ) → Z, SA ∅ γ ∧ γ t₀ = z := by
  obtain ⟨F, hF, h⟩ := spread_fun hz
  exact ⟨fun t => F t (), hF.comp (f := fun t => (t, ())) (SA.self.prod_mk (SA.const SA.punit)), h ()⟩

namespace Generic

/-- Semialgebraic functions are continuous at generic points. -/
theorem continuousAt (h : Generic t₀) {γ : (Fin r → ℝ) → ℝ} (hγ : SA ∅ γ) : ContinuousAt γ t₀ := by
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn ha
    exact (h (fun t => (q : ℝ) < γ t) (by sadef) h2).mono fun t ht => h1.trans ht
  · intro a ha
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn ha
    exact (h (fun t => γ t < (q : ℝ)) (by sadef) h1).mono fun t ht => lt_trans ht h2

theorem continuousAt_pi (h : Generic t₀) {n : ℕ} {γ : (Fin r → ℝ) → Fin n → ℝ} (hγ : SA ∅ γ) :
    ContinuousAt γ t₀ := _root_.continuousAt_pi.2 fun i => h.continuousAt (hγ.app i)

/-- **Joint continuity.** If `G` is semialgebraic over `∅`, `T` is a semialgebraic set and
`G(t₀,·)` is continuous on `T`, then `G` is continuous at `(t₀,y)` relative to `ℝ^r × T`. -/
theorem joint (h : Generic t₀) {n : ℕ} {T : Set (Fin n → ℝ)} (hT : SA ∅ (fun y => y ∈ T))
    {G : (Fin r → ℝ) → (Fin n → ℝ) → ℝ} (hG : SA ∅ (fun q : (Fin r → ℝ) × (Fin n → ℝ) => G q.1 q.2))
    (hc : ContinuousOn (G t₀) T) : ∀ y₀ ∈ T, ∀ ε > 0, ∃ δ > 0, ∀ t, dist t t₀ < δ → ∀ y ∈ T,
      dist y y₀ < δ → |G t y - G t₀ y₀| < ε := by
  -- the set of exceptions is semialgebraic over `t₀`
  have hbad : SA (range t₀) (fun y₀ : Fin n → ℝ => y₀ ∈ T ∧ ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : Fin r → ℝ, dist t t₀ < δ → ∀ y : Fin n → ℝ, y ∈ T →
        dist y y₀ < δ → |G t y - G t₀ y₀| < ε) := by
    have hT' : SA (range t₀) (fun y => y ∈ T) := hT.of_empty
    have hG' : SA (range t₀) (fun q : (Fin r → ℝ) × (Fin n → ℝ) => G q.1 q.2) := hG.of_empty
    have ht : ∀ {X : Type} [SACoord X], SA (range t₀) (fun _ : X => t₀) :=
      SA.const (SA.pi fun i => SA.of_mem (mem_range_self i))
    sadef
  by_contra hne
  push Not at hne
  obtain ⟨y₁, hy₁, ε₁, hε₁, hy₁'⟩ := hne
  obtain ⟨y₀, ⟨hy₀, hb⟩, hy₀c⟩ := hbad.point ⟨y₁, hy₁, fun H => by
    obtain ⟨δ, hδ, h'⟩ := H ε₁ hε₁
    obtain ⟨t, ht, y, hy, hyy, hh⟩ := hy₁' δ hδ
    exact absurd (h' t ht y hy hyy) (not_lt.2 hh)⟩
  apply hb
  intro ε hε
  obtain ⟨η, hη, rfl⟩ := spread_const hy₀c
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousOn_iff.1 hc _ hy₀ q hq0
  obtain ⟨δ, hδ0, hδ⟩ := exists_rat_btwn hδ₁
  have hH : SA ∅ (fun t => G t (η t)) := hG.comp (f := fun t => (t, η t)) (SA.self.prod_mk hη)
  have h2 : ∀ᶠ t in 𝓝 t₀, ∀ y : Fin n → ℝ, y ∈ T → dist y (η t) < δ → |G t y - G t (η t)| < q := by
    refine h _ (by sadef) fun y hy hyy => ?_
    have := h1 y hy (hyy.trans hδ)
    rwa [Real.dist_eq] at this
  have h3 : ∀ᶠ t in 𝓝 t₀, |G t (η t) - G t₀ (η t₀)| < q := by
    have := Metric.tendsto_nhds.1 (h.continuousAt hH) q hq0
    simpa [Real.dist_eq] using this
  have h4 : ∀ᶠ t in 𝓝 t₀, dist (η t) (η t₀) < δ / 2 :=
    Metric.tendsto_nhds.1 (h.continuousAt_pi hη) _ (by positivity)
  obtain ⟨δ₂, hδ₂, h5⟩ := Metric.eventually_nhds_iff.1 (h2.and (h3.and h4))
  refine ⟨min δ₂ (δ / 2), lt_min hδ₂ (by positivity), fun t ht y hy hyy => ?_⟩
  obtain ⟨a, b, c⟩ := h5 (ht.trans_le (min_le_left _ _))
  have h6 : dist y (η t) < δ := by
    have e1 := dist_triangle_right y (η t) (η t₀)
    have e2 := hyy.trans_le (min_le_right _ _)
    linarith
  have a' := a y hy h6
  have e3 := abs_sub_le (G t y) (G t (η t)) (G t₀ (η t₀))
  linarith

end Generic

end SemialgMoments.VolTame

end
