module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cert
public import SemialgMoments.R.Base
public import SemialgMoments.R.RectCylinder

/-! Real-parameter version (`SA univ` in place of `SA ∅`, real in place of rational or algebraic
coefficients) of the relevant part of `OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cert`. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence
open_orig OAI.NumberTheory.Transcendence.Rect
namespace SemialgMoments.R.Rect

open Set Filter Topology

open Geo
open scoped ContDiff

variable {n : ℕ}

/-! ## From the cube to Euclidean space -/

@[sadef] lemma wide_sa : SA Set.univ (@wide n) := by unfold wide stretch; sadef

lemma wide_smooth : ContDiffOn ℝ ω (@wide n) box := by
  refine contDiffOn_pi.mpr fun i => ?_
  exact (((contDiffOn_const.sub (Ready.coord i).smooth).inv
    (fun _ hx => (sub_pos.mpr (mem_box.mp hx i).2).ne')).sub
    ((Ready.coord i).smooth.inv (fun _ hx => (box_pos hx i).ne')))

/-! ## SA leaves -/

@[sadef] lemma sa_tile : SA Set.univ (fun x => x ∈ @tile n) := by
  simp only [mem_tile, mem_Icc]
  sadef

private lemma sa_shrink {ι : Type} [Fintype ι] {s U : Set (ι → ℝ)}
    (hs : IsCompact s) (hU : IsOpen U) (h : s ⊆ U) :
    ∃ t, SA Set.univ (fun x => x ∈ t) ∧ s ⊆ t ∧ t ⊆ U := by
  have H (x : s) : ∃ v, IsOpen v ∧ x.val ∈ v ∧ v ⊆ U ∧ SA Set.univ (fun y => y ∈ v) := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU _ (h x.property)
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (half_pos hε)
    have hd : DenseRange (fun q : ι → ℚ => fun i => (q i : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    obtain ⟨q, hq⟩ := hd.exists_dist_lt x.val hr
    refine ⟨Metric.ball _ r, Metric.isOpen_ball, hq, ?_, ?_⟩
    · exact fun y hy => hb ((dist_triangle_right y x.val _).trans_lt
        ((add_lt_add (Metric.mem_ball.mp hy) hq).trans (by linarith)))
    · simp only [Metric.mem_ball]; sadef
  choose v hv hx hsub hsa using H
  obtain ⟨b, hb⟩ := hs.elim_finite_subcover v hv
    (fun x hxs => mem_iUnion.mpr ⟨⟨x, hxs⟩, hx _⟩)
  rw [← Finset.set_biUnion_coe, biUnion_eq_iUnion] at hb
  refine ⟨_, ?_, hb, iUnion_subset fun _ => hsub _⟩
  simp only [mem_iUnion]
  sadef

variable {m : ℕ}

lemma sa_solution (p : Eqns n m) :
    SA Set.univ (fun t : BoxSpace n × BoxSpace m => PolyImplicit.Solution p t.1 t.2) := by
  have he : SA Set.univ (fun t : BoxSpace n × BoxSpace m => Sum.elim t.1 t.2) :=
    SA.pi (by rintro (i|j) <;> simp <;> sadef)
  have hp (q : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
      SA Set.univ (fun t : BoxSpace n × BoxSpace m => MvPolynomial.aeval (Sum.elim t.1 t.2) q) :=
    SA.mv_aeval _ he (fun _ => constR _)
  unfold PolyImplicit.Solution PolyImplicit.jac
  simp only [Matrix.det_apply', Matrix.of_apply]
  sadef

lemma System.exists_sa (S : System n) : ∃ f, SA Set.univ f ∧ EqOn f S.y tile := by
  classical
  let g x := Sum.elim x (S.y x)
  have hc : IsCompact (g '' tile) := by
    apply compact_tile.image_of_continuousOn
    refine continuousOn_pi.mpr ?_
    rintro (i|j)
    · exact (continuous_apply _).continuousOn
    · exact continuousOn_pi.mp S.cont j
  obtain ⟨U, hU, hsub, huniq⟩ := PolyImplicit.exists_uniq_nbhd compact_tile S.cont S.sol
  obtain ⟨t, ht, hst, htu⟩ := sa_shrink hc hU (image_subset_iff.mpr hsub)
  have hsol := sa_solution S.p
  have he : SA Set.univ (fun z : BoxSpace n × BoxSpace S.m => Sum.elim z.1 z.2) :=
    SA.pi (by rintro (i|j) <;> simp <;> sadef)
  refine ⟨tile.indicator S.y, ?_, (fun _ hx => indicator_of_mem hx _)⟩
  refine SA.of_unique (p := fun x y =>
    (x ∈ tile → Sum.elim x y ∈ t ∧ PolyImplicit.Solution S.p x y) ∧
    (x ∉ tile → y = 0)) (by sadef) ?_ ?_
  · exact fun x => ⟨fun hx => by
      rw [indicator_of_mem hx]; exact ⟨hst ⟨_, hx, rfl⟩, S.sol x hx⟩,
      fun hx => indicator_of_notMem hx _⟩
  · intro x y h
    by_cases hx : x ∈ tile
    · rw [indicator_of_mem hx]
      exact huniq x _ _ (hsub _ hx) (htu (h.1 hx).1) (S.sol _ hx) (h.1 hx).2
    · rw [indicator_of_notMem hx, h.2 hx]

end SemialgMoments.R.Rect
