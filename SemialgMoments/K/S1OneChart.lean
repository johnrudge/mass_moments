module

public import Problem26.S1.OneChart
public import SemialgMoments.K.Base
public import SemialgMoments.K.S1Chart

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.S1.OneChart`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.S1 Problem26
namespace SemialgMoments.K.S1

open OAI.NumberTheory.Transcendence Set Filter Topology
open_orig OAI.NumberTheory.Transcendence.Rect

variable {n N : ℕ}

/-- A bounded `Ready` function that vanishes at a point of the closed cube (through its
continuous extension) vanishes on every point of the closed cube with at least the same zero
coordinates. -/
lemma zero_pattern {E Ê : BoxSpace N → ℝ} (hE : Ready E) (hÊ : Gate Ê) (he : EqOn E Ê box)
    (hb : ∀ x ∈ box, |E x| ≤ 1) {p : BoxSpace N} (hp : p ∈ tile) (hp0 : Ê p = 0) :
    ∀ x ∈ tile, (∀ k, p k = 0 → x k = 0) → Ê x = 0 := by
  rcases hE with h0 | ⟨d, u, hu, hun, hEu⟩
  · intro x hx _
    exact from_box (p := (· = 0)) hÊ.cont isClosed_singleton
      (fun y hy => (he hy).symm.trans (h0 y hy)) x hx
  have hd : 0 ≤ d := by
    by_contra hd
    exact ((show Order d E from ⟨u, hu, hun, hEu⟩).pole hd).unbdd 1 hb
  have hcont : ContinuousOn (fun x => Ê x - laur d x * u x) tile :=
    hÊ.cont.sub ((laur_gate hd).cont.mul hu.cont)
  have hEq : ∀ x ∈ tile, Ê x - laur d x * u x = 0 :=
    from_box (p := (· = 0)) hcont isClosed_singleton fun y hy => by
      rw [← he hy, hEu y hy]; ring
  have hlp : laur d p = 0 := by
    have h1 := hEq p hp
    rw [hp0, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hun p hp)
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hlp
  have hdk : d k ≠ 0 := by
    intro h; rw [h, zpow_zero] at hk; exact one_ne_zero hk
  have hpk : p k = 0 := (zpow_eq_zero_iff hdk).mp hk
  intro x hx hxp
  have hlx : laur d x = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hxp k hpk, zero_zpow _ hdk])
  have := hEq x hx
  rwa [hlx, zero_mul, sub_zero] at this

end SemialgMoments.K.S1
