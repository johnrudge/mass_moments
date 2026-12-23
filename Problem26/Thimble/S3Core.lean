module

public import Problem26.S1.Poly
public import OAI.NumberTheory.Transcendence.Geo.SA.Triangulate

/-!
# S3 core: the cut contraction on a compact semialgebraic space

Generic part of block S3 (paper, proof of Proposition 10.1, the retraction). The lemmas up to
`neighborhood` are copied (and slightly strengthened: the straight-line formula `f ∘ H = mix`) from
OAI `Geo/SA/TopologyStep.lean` (`Cut.normalize`, `Cut.project`, `Cut.mix`, `Cut.move`,
`Cut.neighborhood`, not public there).

`contraction_core`: on a compact `SASpace ∅` space `X` with a continuous `SA ∅` function
`F : X → ℂ` and a finite family of `SA ∅` subsets `s b`, there are an open `SA ∅` set `U` and a
continuous `SA ∅` homotopy `H : I × U → U` with `H(0, ·) = id`, preserving every `s b` (both ways)
for `t ≠ 1`, with `|F(H(t, u))| → 0` uniformly as `t → 1`, and such that a neighbourhood
`{|F| < m}` of the zero set lies in `U` and its `H`-paths stay in `{|F| < 1/2}`.
-/

@[expose] public section
noncomputable section

namespace Problem26.Thimble.S3

open Set Topology OAI.NumberTheory.Transcendence Geo Cut
open scoped unitInterval

variable {k : Set ℝ} {V : Type} [Fintype V]

local notation "D" => barycentricSimplex V

variable {Y : Type} [TopologicalSpace Y] [SACoord Y]

lemma normalize {g : Y → V → ℝ} (cg : Continuous g) (hg : SA k g)
    (hn : ∀ y i, 0 ≤ g y i) (hp : ∀ y, ∃ i, 0 < g y i) :
    ∃ f : Y → D, Continuous f ∧ SA k f ∧ ∀ y, face (f y) = {i | 0 < g y i} := by
  have pos (y) : 0 < ∑ i, g y i := by
    obtain ⟨i,h⟩ := hp y
    exact Finset.sum_pos' (fun _ _ => hn ..) ⟨i,Finset.mem_univ _,h⟩
  let f (y) : D :=
    ⟨fun i => g y i / ∑ j, g y j, fun i => div_nonneg (hn ..) (pos y).le,
      (Finset.sum_div ..).symm.trans (div_self (pos y).ne')⟩
  refine ⟨f, Continuous.subtype_mk (continuous_pi fun i => ((continuous_apply i).comp cg).div
    (by fun_prop) (fun y => (pos y).ne')) _, SA.subtype_iff.mpr ?_,
    fun y => Set.ext fun _ => div_pos_iff_of_pos_right (pos y)⟩
  change SA k (fun y i => g y i / ∑ j, g y j)
  sadef

lemma project {g : Y → D} (cg : Continuous g) (hg : SA k g)
    {s : Set V} (hp : ∀ y, ∃ i ∈ s, i ∈ face (g y)) :
    ∃ f : Y → D, Continuous f ∧ SA k f ∧ ∀ y, face (f y) ⊆ face (g y) ∩ s := by
  classical
  obtain ⟨f,cf,hf,e⟩ := normalize (k := k)
    (g := fun y i => if i ∈ s then (g y).val i else 0) (by
      apply continuous_pi
      intro i
      split
      · exact (continuous_apply i).comp cg.subtype_val
      · exact continuous_const)
    (by sadef)
    (by intro y i; split; exact (g y).property.1 i; exact le_rfl) (fun y => by
      obtain ⟨i,hi,h⟩ := hp y
      exact ⟨i, by rw [ite_eq_left hi]; exact h⟩)
  refine ⟨f,cf,hf,fun y => ?_⟩
  rw [e]
  intro i h
  rw [mem_ofPred] at h
  split at h
  · exact ⟨h,by assumption⟩
  · exact h.false.elim

def mix (t : I) (v w : D) : D :=
  ⟨(1 - (t : ℝ)) • v.val + (t : ℝ) • w.val,
    BarycentricSimplex.convex V v.property w.property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel ..)⟩

lemma mix_zero (v w : D) : mix 0 v w = v := Subtype.ext (by simp [mix])
lemma mix_one (v w : D) : mix 1 v w = w := Subtype.ext (by simp [mix])

lemma mix_face {t : I} (ht : t ≠ 1) {v w : D} (h : face w ⊆ face v) :
    face (mix t v w) = face v := by
  have hp : 0 < 1 - (t : ℝ) := sub_pos.mpr ((le_one_I t).lt_of_ne ht)
  ext i
  change 0 < (1 - (t : ℝ)) * v.val i + (t : ℝ) * w.val i ↔ 0 < v.val i
  refine ⟨fun hi => ?_,fun hi => add_pos_of_pos_of_nonneg (mul_pos hp hi)
    (mul_nonneg t.property.1 (w.property.1 i))⟩
  contrapose! hi
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le hi)
    (mul_nonpos_of_nonneg_of_nonpos t.property.1 (le_of_not_gt fun h' => hi.not_gt (h h')))

/-- The straight line moves by at most `1 - t` (sup distance). -/
lemma dist_mix_le (t : I) (v w : D) : dist (mix t v w) w ≤ 1 - (t : ℝ) := by
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  rw [Subtype.dist_eq]
  refine (dist_pi_le_iff h1).mpr fun i => ?_
  have hv := v.property.1 i
  have hw := w.property.1 i
  have hv1 : v.val i ≤ 1 := BarycentricSimplex.le_one v i
  have hw1 : w.val i ≤ 1 := BarycentricSimplex.le_one w i
  change dist ((1 - (t : ℝ)) * v.val i + (t : ℝ) * w.val i) (w.val i) ≤ _
  rw [Real.dist_eq, show (1 - (t : ℝ)) * v.val i + (t : ℝ) * w.val i - w.val i =
    (1 - (t : ℝ)) * (v.val i - w.val i) by ring, abs_mul, abs_of_nonneg h1]
  have : |v.val i - w.val i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

variable [PartialOrder V] {K A B : Set V}

lemma face_transfer {v w : D} (hv : v ∈ region K A) (h : face w = face v) :
    w ∈ region K A := by unfold region; rw [mem_ofPred, h]; exact hv

lemma face_mem {v w : D} (hv : v ∈ region K A)
    (h : face w ⊆ face v) (hb : face w ⊆ B) : w ∈ region K B := by
  have ne : (face w).Nonempty := by
    by_contra hn
    have : ∑ i, w.val i ≤ 0 :=
      Finset.sum_nonpos fun i _ => le_of_not_gt fun h => hn ⟨i,h⟩
    rw [w.property.2] at this
    exact not_le_of_gt zero_lt_one this
  have hc := hv.1.mono h
  obtain ⟨i,hi⟩ := (face w).toFinite.exists_maximal ne
  exact ⟨hc,h.trans hv.2.1,i,hb hi.1,hi.1,fun _ hj =>
    (hc.total hj hi.1).elim id (hi.2 hj)⟩

variable {X : Type} [TopologicalSpace X] [SACoord X]
    {f : X → barycentricSimplex V}

lemma region_of (hr : range f = region K A) (x : X) : f x ∈ region K A :=
  hr ▸ mem_range_self x

omit [PartialOrder V] [TopologicalSpace X] in
lemma sa_of [SAObject k X] (inj : Function.Injective f) (hf : SA k f)
    {Z : Type} [SACoord Z] {g : Z → X}
    (h : SA k (fun z => f (g z))) : SA k g :=
  SA.of_iff (fun z x => f (g z) = f x) (h.pre_fst.eq (hf.comp SA.self.snd))
    fun _ _ => inj.eq_iff.symm

/-- Membership in a triangulated subset only depends on the face. -/
lemma mem_iff_of_face (inj : Function.Injective f) {s : Set X} (hs : f '' s = region K B)
    {x y : X} (h : face (f x) = face (f y)) : x ∈ s ↔ y ∈ s := by
  have mem x : f x ∈ region K B ↔ x ∈ s := by rw [← hs, inj.mem_set_image]
  rw [← mem, ← mem]
  exact ⟨fun hy => face_transfer hy h.symm, fun hy => face_transfer hy h⟩

variable [SASpace k X]

/-- `Cut.move`, also returning the straight-line formula. -/
lemma move (ee : IsEmbedding f) (hf : SA k f) (hr : range f = region K A)
    {U : Set X} (stable : ∀ x y, face (f x) = face (f y) → y ∈ U → x ∈ U)
    {g : U → D} (cg : Continuous g) (hg : SA k g)
    (target : ∀ u, face (g u) ⊆ face (f u) ∧ g u ∈ f '' U) :
    ∃ H : I × U → U, Continuous H ∧ SA k H ∧
      (∀ u, H (0,u) = u) ∧ (∀ u, f (H (1,u)).val = g u) ∧
      (∀ t, t ≠ 1 → ∀ u, face (f (H (t,u)).val) = face (f u.val)) ∧
      (∀ p, f (H p).val = mix p.1 (f p.2) (g p.2)) := by
  let h (p : I × U) := mix p.1 (f p.2) (g p.2)
  have mem (p) : h p ∈ f '' U := by
    rcases p with ⟨t,u⟩
    change mix t (f u) (g u) ∈ f '' U
    by_cases ht : t = 1
    · rw [ht, mix_one]; exact (target u).2
    have e := mix_face ht (target u).1
    obtain ⟨x,hx⟩ := hr.symm ▸ face_transfer (region_of hr u) e
    exact ⟨x,stable x u (by rw [hx,e]) u.property,hx⟩
  choose F hF eq using mem
  have cf := ee.continuous
  have cF : Continuous F :=
    ee.continuous_iff.mpr (by rw [show f ∘ F = h from funext eq]; unfold h mix; fun_prop)
  have sF : SA k F := sa_of ee.injective hf (by rw [funext eq]; unfold h mix; sadef)
  exact ⟨fun p => ⟨F p,hF p⟩, cF.subtype_mk _, SA.subtype_iff.mpr sF,
    fun u => Subtype.ext (ee.injective ((eq _).trans (mix_zero ..))),
    fun u => (eq _).trans (mix_one ..),
    fun t ht u => (congrArg face (eq _)).trans (mix_face ht (target u).1),
    fun p => eq p⟩

omit [PartialOrder V] [SACoord X] [SASpace k X] in
lemma star_open (ee : IsEmbedding f) (i : V) : IsOpen {x | i ∈ face (f x)} :=
  isOpen_lt continuous_const ((continuous_apply i).comp ee.continuous.subtype_val)

/-- `Cut.neighborhood`, with the homotopy exposed. -/
lemma neighborhood (ee : IsEmbedding f) (hf : SA k f) (hr : range f = region K A)
    {s : Set X} (hs : f '' s = region K B) :
    ∃ (U : Set X), s ⊆ U ∧ IsOpen U ∧ SA k (· ∈ U) ∧ ∃ (g : U → D) (H : I × U → U),
      Continuous H ∧ SA k H ∧ (∀ u, H (0,u) = u) ∧ (∀ u, (H (1,u)).val ∈ s) ∧
      (∀ t, t ≠ 1 → ∀ u, face (f (H (t,u)).val) = face (f u.val)) ∧
      (∀ p, f (H p).val = mix p.1 (f p.2) (g p.2)) := by
  let U := {x | ∃ i ∈ B, i ∈ face (f x)}
  have mem x : f x ∈ region K B ↔ x ∈ s := by rw [← hs, ee.injective.mem_set_image]
  have sub : s ⊆ U := by
    intro x hx
    obtain ⟨i,hi,h⟩ := ((mem x).mpr hx).2.2
    exact ⟨i,hi,h.1⟩
  have st x y (e : face (f x) = face (f y)) : y ∈ U → x ∈ U :=
    fun ⟨i,hi,h⟩ => ⟨i,hi,e.symm ▸ h⟩
  refine ⟨U,sub,?_,?_,?_⟩
  · rw [show U = ⋃ i ∈ B, {x | i ∈ face (f x)} by ext; simp [U]]
    exact isOpen_biUnion fun i _ => star_open ee i
  · change SA k (fun x => ∃ i ∈ B, 0 < (f x).val i)
    sadef
  obtain ⟨g,cg,hg,e⟩ := project (s := B) (ee.continuous.comp continuous_subtype_val)
    (hf.restrict U) (fun u => u.property)
  have rg u : g u ∈ region K B :=
    face_mem (region_of hr u) ((e u).trans inter_subset_left) ((e u).trans inter_subset_right)
  obtain ⟨H,ch,sh,h0,h1,he,hmix⟩ := move ee hf hr st cg hg fun u =>
    ⟨(e u).trans inter_subset_left,image_mono sub (hs.symm ▸ rg u)⟩
  have back u : (H (1,u)).val ∈ s := by rw [← mem,h1]; exact rg u
  exact ⟨g, H, ch, sh, h0, back, he, hmix⟩

section Core

variable {X : Type} [TopologicalSpace X] [SACoord X] [SASpace ∅ X] [CompactSpace X]

/-- **The cut contraction** (generic form of S3). -/
theorem contraction_core [SA.QE] {ι : Type} [Finite ι] (F : X → ℂ) (hFc : Continuous F)
    (hFsa : SA ∅ F) (s : ι → Set X) (hs : ∀ b, SA ∅ (· ∈ s b)) :
    ∃ (U : Set X), IsOpen U ∧ SA ∅ (· ∈ U) ∧ ∃ H : I × U → U, Continuous H ∧ SA ∅ H ∧
      (∀ u, H (0,u) = u) ∧
      (∀ t, t ≠ 1 → ∀ u b, ((H (t,u)).val ∈ s b ↔ u.val ∈ s b)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ t : I, 1 - (t : ℝ) < η → ∀ u, ‖F (H (t,u))‖ < ε) ∧
      (∃ m > 0, ∀ x, ‖F x‖ < m → ∃ hx : x ∈ U, ∀ t, ‖F (H (t,⟨x,hx⟩))‖ < 1/2) := by
  obtain ⟨V, _, _, f, K, ee, hf, ⟨A, hr⟩, hsb⟩ := Cut.triangulation (k := ∅)
    (fun b : Option ι => b.elim {x | F x = 0} s) (by
      rintro (_|b)
      · change SA ∅ (fun x => F x = 0); sadef
      · exact hs b)
  choose A' hA' using hsb
  obtain ⟨U, sub, hUo, hUsa, g, H, ch, sh, h0, h1, hface, hmix⟩ :=
    neighborhood ee hf hr (hA' none)
  have hZ1 : ∀ u, F (H (1,u)).val = 0 := fun u => h1 u
  have hpres : ∀ t, t ≠ 1 → ∀ u b, ((H (t,u)).val ∈ s b ↔ u.val ∈ s b) :=
    fun t ht u b => mem_iff_of_face ee.injective (hA' (some b)) (hface t ht u)
  have hpresZ : ∀ t, t ≠ 1 → ∀ u, (F (H (t,u)).val = 0 ↔ F u.val = 0) :=
    fun t ht u => mem_iff_of_face ee.injective (hA' none) (hface t ht u)
  refine ⟨U, hUo, hUsa, H, ch, sh, h0, hpres, ?_, ?_⟩
  · -- uniform convergence through the compact image of the embedding
    intro ε hε
    let e := ee.toHomeomorph
    haveI : CompactSpace (range f) := e.compactSpace
    have uc : UniformContinuous (F ∘ e.symm) :=
      CompactSpace.uniformContinuous_of_continuous (hFc.comp e.symm.continuous)
    obtain ⟨η, hη, hd⟩ := Metric.uniformContinuous_iff.mp uc ε hε
    refine ⟨η, hη, fun t ht u => ?_⟩
    have hab : dist (e (H (t,u)).val) (e (H (1,u)).val) < η := by
      rw [Subtype.dist_eq]
      change dist (f (H (t,u)).val) (f (H (1,u)).val) < η
      rw [hmix (t,u), hmix (1,u), mix_one]
      exact (dist_mix_le t _ _).trans_lt ht
    have := hd hab
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at this
    rwa [hZ1 u, dist_zero_right] at this
  · -- the tube lemma and a positive minimum of `|F|` off the good neighbourhood
    let W : Set U := {u | ∀ t, ‖F (H (t,u))‖ < 1/2}
    have hW : IsOpen W := by
      have hc : IsClosed {p : I × U | 1/2 ≤ ‖F (H p)‖} :=
        isClosed_le continuous_const (continuous_norm.comp (hFc.comp
          (continuous_subtype_val.comp ch)))
      have e : Wᶜ = Prod.snd '' {p : I × U | 1/2 ≤ ‖F (H p)‖} := by
        ext u
        simp only [W, mem_compl_iff, mem_setOf_eq, not_forall, not_lt, mem_image, Prod.exists,
          exists_and_right, exists_eq_right]
      exact isClosed_compl_iff.mp (e ▸ isClosedMap_snd_of_compactSpace _ hc)
    let W' : Set X := Subtype.val '' W
    have hW' : IsOpen W' := hUo.isOpenMap_subtype_val W hW
    have hZW : ∀ x, F x = 0 → x ∈ W' := by
      intro x hx
      refine ⟨⟨x, sub hx⟩, fun t => ?_, rfl⟩
      by_cases ht : t = 1
      · rw [ht, hZ1]; simp
      · rw [(hpresZ t ht _).mpr hx]; simp
    have key : ∃ m > 0, ∀ x, ‖F x‖ < m → x ∈ W' := by
      by_cases hC : (W'ᶜ).Nonempty
      · obtain ⟨x0, hx0, hmin⟩ := hW'.isClosed_compl.isCompact.exists_isMinOn hC
          (continuous_norm.comp hFc).continuousOn
        refine ⟨‖F x0‖, norm_pos_iff.mpr fun h => hx0 (hZW x0 h), fun x hx => ?_⟩
        by_contra hxW
        exact absurd (hmin hxW) (not_le.mpr hx)
      · exact ⟨1, one_pos, fun x _ => by
          by_contra h; exact hC ⟨x, h⟩⟩
    obtain ⟨m, hm, hmW⟩ := key
    refine ⟨m, hm, fun x hx => ?_⟩
    obtain ⟨u, hu, hux⟩ := hmW x hx
    subst hux
    exact ⟨u.property, hu⟩

end Core

end Problem26.Thimble.S3
