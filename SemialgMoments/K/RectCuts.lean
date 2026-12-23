module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cuts
public import SemialgMoments.K.Base

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cuts`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig OAI.NumberTheory.Transcendence.Rect
namespace SemialgMoments.K.Rect

open Set Filter Topology

open Geo

variable {s : Set ℝ}

variable {K : Set ℝ} {X : Type*} [SACoord X]

/-- A family of fans partitioning the unit interval, up to finitely many
points on each fiber. Only nonzero slopes are used. -/
structure Fan {Y : Type*} (ι : Type*) (marks : Y → Set ℝ) where
  a : ι → Y → ℝ
  b : ι → Y → ℝ
  good (x i) : b i x ≠ 0 → ∀ t ∈ Ioo 0 2, a i x + b i x * t ∈ Ioo 0 1 \ marks x
  sep (x i j) : b i x ≠ 0 → b j x ≠ 0 → ∀ t ∈ Ioo 0 1, ∀ u ∈ Ioo 0 1,
    a i x + b i x * t = a j x + b j x * u → i = j
  cover (x) : ∀ z ∈ Ioo 0 1, ∃ i, b i x ≠ 0 ∧ ∃ t ∈ Icc 0 1, a i x + b i x * t = z

private def edge (l r : ℝ) (b : Bool) := cond b r l

private def speed (l r : ℝ) (b : Bool) := cond b ((l-r)/2) ((r-l)/2)

variable {l r t u : ℝ} {b : Bool}

private lemma speed_ne : speed l r b ≠ 0 ↔ l ≠ r := by
  cases b <;> simp [speed, sub_eq_zero, eq_comm (a := r) (b := l)]

private lemma inside (h : l < r) (ht : t ∈ Ioo 0 2) :
    edge l r b + speed l r b * t ∈ Ioo l r := by
  have lo := mul_pos (sub_pos.mpr h) ht.1
  have hi := mul_pos (sub_pos.mpr h) (sub_pos.mpr ht.2)
  cases b <;> simp [edge, speed] <;> constructor <;> linarith

private lemma beside {b'} (h : l < r) (ht : t < 1) (hu : u < 1)
    (he : edge l r b + speed l r b * t = edge l r b' + speed l r b' * u) : b = b' := by
  have ht' := mul_pos (sub_pos.mpr h) (sub_pos.mpr ht)
  have hu' := mul_pos (sub_pos.mpr h) (sub_pos.mpr hu)
  by_contra hn
  cases b <;> cases b' <;> try contradiction
  all_goals simp [edge, speed] at he; linarith

private lemma along {z} (hz : z ∈ Ioc l r) :
    ∃ b, ∃ t ∈ Icc 0 1, edge l r b + speed l r b * t = z := by
  obtain ⟨hl, hr⟩ := hz
  have h := sub_pos.mpr (hl.trans_le hr)
  rcases le_total (z-l) (r-z) with he|he
  · refine ⟨false, 2*(z-l)/(r-l), ⟨by positivity, (div_le_one h).mpr (by linarith)⟩, ?_⟩
    simp [edge, speed]; field_simp; ring
  · refine ⟨true, 2*(r-z)/(r-l), ⟨by positivity, (div_le_one h).mpr (by linarith)⟩, ?_⟩
    simp [edge, speed]; field_simp; ring

lemma exists_fan {s : X → Set ℝ} {d} (hf : ∀ x, (s x).Finite)
    (hd : ∀ x, (s x).ncard < d)
    (hs : SA K (fun p : X × ℝ => p.2 ∈ s p.1)) :
    ∃ F : Fan (Fin d × Bool) s, (∀ i, SA K (F.a i)) ∧ ∀ i, SA K (F.b i) := by
  have hsa := sa_tick hf hs
  let l (i : Fin d) (x : X) := tick (s x) i.val
  let r (i : Fin d) (x : X) := tick (s x) (i.val+1)
  have lt {i x b} (h : speed (l i x) (r i x) b ≠ 0) : l i x < r i x :=
    lt_of_le_of_ne (tick_mono (hf x) (Nat.le_succ _)) (speed_ne.mp h)
  refine ⟨⟨fun i x => edge (l i.1 x) (r i.1 x) i.2, fun i x => speed (l i.1 x) (r i.1 x) i.2,
    ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x i h t ht
    have hh := inside (b := i.2) (lt h) ht
    exact ⟨⟨(tick_nonneg (hf x) _).trans_lt hh.1, hh.2.trans_le (tick_le (hf x) _)⟩,
      tick_free (hf x) hh⟩
  · rintro x ⟨i, b⟩ ⟨j, c⟩ hi hj t ht u hu e
    dsimp only at hi hj e
    have hit := inside (b := b) (lt hi) ⟨ht.1, ht.2.trans one_lt_two⟩
    have hju := inside (b := c) (lt hj) ⟨hu.1, hu.2.trans one_lt_two⟩
    rw [e] at hit
    rcases lt_trichotomy i j with h|rfl|h
    · exact False.elim ((hju.1.trans hit.2).not_ge (tick_mono (hf x) h))
    · exact Prod.ext rfl (beside (lt hi) ht.2 hu.2 e)
    · exact False.elim ((hit.1.trans hju.2).not_ge (tick_mono (hf x) h))
  · intro x z hz
    obtain ⟨i, hi⟩ := tick_cross (hf x) (hd x) hz
    obtain ⟨b, hb⟩ := along hi
    exact ⟨(i, b), speed_ne.mpr (hi.1.trans_le hi.2).ne, hb⟩
  · rintro ⟨i, _|_⟩
    · exact hsa i.val
    · exact hsa (i.val+1)
  · rintro ⟨i, _|_⟩ <;> simp [speed, l, r] <;> exact ((hsa _).sub (hsa _)).div (by sadef)

end SemialgMoments.K.Rect
