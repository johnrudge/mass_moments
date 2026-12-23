module

public import OAI.NumberTheory.Transcendence.Exponential.Probe.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Nonlinear pads

This is the heart of the finite probe construction. At every Galois place we use
a quadratic pad coordinate per marker. At the reference place the teeth are
linear modulo the F-image, and only the quadratic part is absorbed by F. Away,
on success, entire teeth can coincide modulo that image: the quadratic has
a reflection symmetry. Although we save just one bit here, we profit by being
able to use success criteria of positive density rather than divisor density.

Everything here is local to a prime and a cell.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

open Function

/-! ### Shift-surjectivity -/

@[expose] public def Shiftable {X Y : Type*} [Add Y] (f : X → Y) : Prop :=
  ∀ y, ∃ e : Equiv.Perm X, ∀ x, f (e x) = f x + y

namespace Board

section
variable (B : Board)

/-- Single-cell label at one modulus. -/
public abbrev Tag (q : ℕ) := (B.W → ZMod q) × (B.M → ZMod q)

def pL (q : ℕ) (k : B.Slot) (i : B.Island) :
    (B.W → ZMod q) →ₗ[ZMod q] (B.I i → ZMod q) :=
  Matrix.vecMulLinear ((B.T i k).map (fun a => (a : ZMod q)))
end

namespace Packet

variable {B : Board} {q : ℕ} {Γ : Type} [One Γ]










/-! ### Choosing complementary follower digits -/

section linear
open Submodule
open Module (finrank)

variable {K V A I : Type*} [Field K] [Finite K] [Fintype I]
  [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup A] [Module K A] [Finite A]

theorem avoid (p : I → Submodule K V) (hp : ∀ i, p i ≠ ⊤) (hK : Nat.card I < Nat.card K) :
    ∃ v : V, ∀ i, v ∉ p i := by
  by_contra! h
  have low : Nat.card V ≤ Nat.card ((i : I) × p i) := by
    apply Nat.card_le_card_of_surjective (fun x => x.2.1)
    intro v
    obtain ⟨i, hi⟩ := h v
    exact ⟨⟨i, v, hi⟩, rfl⟩
  rw [Nat.card_sigma] at low
  exact lt_irrefl _ (calc
    Nat.card V * Nat.card K ≤ ∑ i, Nat.card (p i) * Nat.card K := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ low
    _ ≤ ∑ _ : I, Nat.card V := Finset.sum_le_sum fun i _ => by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := p i),
        Module.natCard_eq_pow_finrank (K := K) (V := V), ← pow_succ]
      exact Nat.pow_le_pow_right Nat.card_pos (finrank_lt (hp i))
    _ = Nat.card V * Nat.card I := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left hK Nat.card_pos)

/-- Greedy growth. Enlarge the common F subspace to one whose images on A
are full at every slot. -/
theorem grow [Nonempty I]
    (g : I → V →ₗ[K] A) (hg : ∀ i, Surjective (g i)) (hK : Nat.card I < Nat.card K)
    (F : Submodule K V) (m : ℕ) (hV : finrank K F + m ≤ finrank K V)
    (hA : ∀ i, finrank K A ≤ finrank K (F.map (g i)) + m) :
    ∃ D ≥ F, finrank K D = finrank K F + m ∧ ∀ i, D.map (g i) = ⊤ := by
  classical
  induction m generalizing F with
  | zero =>
    exact ⟨F, le_rfl, rfl, fun i =>
      eq_top_of_finrank_eq ((finrank_le _).antisymm (hA i))⟩
  | succ m ih =>
    have hF : F ≠ ⊤ := by intro e; rw [e, finrank_top] at hV; omega
    let p i := if F.map (g i) = ⊤ then F else (F.map (g i)).comap (g i)
    have hp i : p i ≠ ⊤ := by
      unfold p; split
      · exact hF
      · rename_i e
        intro h
        apply e
        have t := map_comap_eq_of_surjective (hg i) (F.map (g i))
        rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr (hg i)] at t
        exact t.symm
    obtain ⟨v, hv⟩ := avoid p hp hK
    have hvF : v ∉ F := by
      obtain ⟨i⟩ := ‹Nonempty I›
      have hFi : F ≤ p i := by
        unfold p; split
        · exact le_rfl
        · exact map_le_iff_le_comap.mp le_rfl
      exact fun h => hv i (hFi h)
    have hdim : finrank K ↥(F ⊔ K ∙ v) + m = finrank K F + (m+1) := by
      rw [finrank_sup_span_singleton hvF]; omega
    have hu i : finrank K A ≤ finrank K ((F ⊔ K ∙ v).map (g i)) + m := by
      rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
      by_cases e : F.map (g i) = ⊤
      · rw [e, top_sup_eq, finrank_top]
        exact Nat.le_add_right _ _
      · have h := hv i
        rw [show p i = _ from ite_eq_right e] at h
        have h' : g i v ∉ F.map (g i) := h
        rw [finrank_sup_span_singleton h']
        specialize hA i
        omega
    obtain ⟨D, hD, hd, h⟩ := ih _ (hdim.trans_le hV) hu
    exact ⟨D, le_trans le_sup_left hD, hd.trans hdim, h⟩

omit [Finite K] in
theorem splitFlag (F D : Submodule K V) (h : F ≤ D)
    (e f : ℕ) (hf : finrank K F = f) (hd : finrank K D = finrank K F + e) :
    ∃ (R : Submodule K V) (l : (R × (Fin e → K) × (Fin f → K)) ≃ₗ[K] V),
      (∀ v ∈ D, ∃ a b, l (0,a,b) = v) ∧
      (∀ v, v ∈ F ↔ ∃ b, l (0,0,b) = v) := by
  let F' := F.comap D.subtype
  have hf' : finrank K F' = f := (comapSubtypeEquivOfLe h).finrank_eq.trans hf
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl F'
  have he : finrank K E = e := by
    have := finrank_add_eq_of_isCompl hE
    omega
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl D
  let r : (Fin e → K) ≃ₗ[K] E := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, he])
  let s : (Fin f → K) ≃ₗ[K] F' := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, hf'])
  let t := (r.prodCongr s).trans (prodEquivOfIsCompl E F' hE.symm)
  let l := ((LinearEquiv.refl K R).prodCongr t).trans (prodEquivOfIsCompl R D hR.symm)
  have lt a b : l (0,a,b) = (t (a,b) : V) := zero_add _
  have ts b : t (0,b) = (s b : D) := by
    change (r 0 : D) + (s b : D) = _
    rw [map_zero, coe_zero, zero_add]
  refine ⟨R, l, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨a,b⟩, heq⟩ := t.surjective ⟨v,hv⟩
    exact ⟨a, b, by rw [lt, heq]⟩
  · intro v; constructor
    · intro hv
      obtain ⟨b, heq⟩ := s.surjective ⟨⟨v,h hv⟩, hv⟩
      exact ⟨b, by rw [lt, ts, heq]⟩
    · rintro ⟨b,rfl⟩
      rw [lt, ts]
      exact (s b).2

end linear


public abbrev Rack (q n : ℕ) := Fin n → ZMod q


/-! ### The reflection saving -/





def branch (b : ZMod q) (i : Fin (q/2+1)) (d : Bool) : ZMod q :=
  if d then b + i.val else b - i.val

theorem branch_surj [NeZero q] (b y : ZMod q) : ∃ i d, branch b i d = y := by
  by_cases h : (y-b).val < q/2+1
  · exact ⟨⟨_,h⟩, true, by simp [branch]⟩
  have : NeZero (y-b) := ⟨by intro e; simp [e] at h⟩
  have h' : (-(y-b)).val < q/2+1 := by rw [ZMod.val_neg_of_ne_zero]; omega
  exact ⟨⟨_,h'⟩, false, by simp [branch]⟩


theorem branch_flip (b : ZMod q) (i : Fin (q/2+1)) (d d' : Bool) :
    branch b i d = branch b i d' ∨ branch b i d + branch b i d' = b+b := by
  cases d <;> cases d'
  · exact Or.inl rfl
  · right; change b - _ + (b + _) = _; abel
  · right; change b + _ + (b - _) = _; abel
  · exact Or.inl rfl


/-! ### Single-prime codec -/




end Packet
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
