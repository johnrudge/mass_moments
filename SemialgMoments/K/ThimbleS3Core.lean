module

public import Problem26.Thimble.S3Core
public import SemialgMoments.K.Base
public import SemialgMoments.K.S1Poly

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.Thimble.S3Core`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.Thimble.S3 Problem26 Problem26.Thimble
namespace SemialgMoments.K.S3

open Set Topology OAI.NumberTheory.Transcendence Geo Cut
open scoped unitInterval

variable {k : Set ℝ} {V : Type} [Fintype V]

variable {Y : Type} [TopologicalSpace Y] [SACoord Y]

variable [PartialOrder V] {K A B : Set V}

variable {X : Type} [TopologicalSpace X] [SACoord X]
    {f : X → barycentricSimplex V}

variable [SASpace k X]

section Core

variable {X : Type} [TopologicalSpace X] [SACoord X] [SASpace kk X] [CompactSpace X]

/-- **The cut contraction** (generic form of S3). -/
theorem contraction_core [SA.QE] {ι : Type} [Finite ι] (F : X → ℂ) (hFc : Continuous F)
    (hFsa : SA kk F) (s : ι → Set X) (hs : ∀ b, SA kk (· ∈ s b)) :
    ∃ (U : Set X), IsOpen U ∧ SA kk (· ∈ U) ∧ ∃ H : I × U → U, Continuous H ∧ SA kk H ∧
      (∀ u, H (0,u) = u) ∧
      (∀ t, t ≠ 1 → ∀ u b, ((H (t,u)).val ∈ s b ↔ u.val ∈ s b)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ t : I, 1 - (t : ℝ) < η → ∀ u, ‖F (H (t,u))‖ < ε) ∧
      (∃ m > 0, ∀ x, ‖F x‖ < m → ∃ hx : x ∈ U, ∀ t, ‖F (H (t,⟨x,hx⟩))‖ < 1/2) := by
  obtain ⟨V, _, _, f, K, ee, hf, ⟨A, hr⟩, hsb⟩ := Cut.triangulation (k := kk)
    (fun b : Option ι => b.elim {x | F x = 0} s) (by
      rintro (_|b)
      · change SA kk (fun x => F x = 0); sadef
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

end SemialgMoments.K.S3
