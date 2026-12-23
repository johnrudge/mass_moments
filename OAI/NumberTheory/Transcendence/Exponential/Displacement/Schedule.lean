module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords
public import Mathlib.Data.Rat.Encodable
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Scheduling and sizes for displacement boards

Here we configure an integer board (`Probe.Board`) and choose its displacement-model
parameters to meet quantitative requirements. The main `exists_schedule` leaves
extra budget for later amplification parameters. Everything needed in the large-prime
margin is allowed to be polynomial in the asymptotic variable `s`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness

open Matrix MvPolynomial PolyAction Probe Filter

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {y : ℂ}
variable {J N : ℕ}




variable {H}

namespace Schedule






end Schedule

/-! ### Entry size -/

variable (H)

section Height

open scoped MvPolynomialNorm




end Height

/-! ### Small relative dimension increment -/

private lemma choose_diff (n k b : ℕ) :
    (n+1) * ((n+b).choose k - n.choose k) ≤ (n+b).choose k * k * b := by
  cases k with
  | zero => simp
  | succ k =>
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, mul_add _ b 1, mul_one, add_comm (_ * b)]
      have h : (n+b+1).choose (k+1) - n.choose (k+1) =
          (n+b).choose k + ((n+b).choose (k+1) - n.choose (k+1)) := by
        rw [Nat.choose_succ_succ, Nat.add_sub_assoc]
        exact Nat.choose_le_choose _ (Nat.le_add_right ..)
      rw [h, mul_add]
      apply Nat.add_le_add
      · rw [← Nat.add_one_mul_choose_eq]
        exact Nat.mul_le_mul_right _ (by omega)
      · exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.choose_le_choose _ (Nat.le_succ _))))

private lemma choose_gap {n k b c : ℕ} (h : k * b * (c+1) ≤ n+1) :
    ((n+b).choose k - n.choose k) * c ≤ n.choose k := by
  have h1 : ((n+b).choose k - n.choose k) * (c+1) ≤ (n+b).choose k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ (choose_diff n k b)).trans ?_
    rw [mul_assoc _ k b, mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans_eq (mul_comm ..)
  rw [mul_add, mul_one] at h1
  omega

/-! ### Asymptotic budget -/

def Grows (f : ℕ → ℕ) : Prop := ∃ A : ℕ, ∀ᶠ s in atTop, f s ≤ s^A

namespace Grows

lemma const (c : ℕ) : Grows (fun _ => c) :=
  ⟨1, (eventually_ge_atTop c).mono (by simp)⟩

lemma base : Grows (fun s => s) := ⟨1, by simp⟩

variable {f g : ℕ → ℕ}

lemma mono (hf : Grows f) (h : ∀ s, g s ≤ f s) : Grows g :=
  let ⟨A,hf⟩ := hf
  ⟨A,hf.mono fun s => le_trans (h s)⟩

lemma max' (hf : Grows f) (hg : Grows g) : Grows (fun s => max (f s) (g s)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use max a b
  filter_upwards [ha,hb,eventually_ge_atTop 1] with s hs ht hp
  exact max_le (hs.trans (Nat.pow_le_pow_right hp (le_max_left ..)))
    (ht.trans (Nat.pow_le_pow_right hp (le_max_right ..)))

lemma mul (hf : Grows f) (hg : Grows g) : Grows (fun s => f s * g s) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use a+b
  filter_upwards [ha,hb] with s hs ht
  rw [pow_add]
  exact Nat.mul_le_mul hs ht

lemma add (hf : Grows f) (hg : Grows g) : Grows (fun s => f s + g s) :=
  ((const 2).mul (hf.max' hg)).mono (by intro s; omega)

lemma pow (hf : Grows f) (k : ℕ) : Grows (fun s => f s ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

lemma cardMon (hf : Grows f) (σ : Type) [Fintype σ] :
    Grows (fun s => Fintype.card (Mon σ (f s))) :=
  ((hf.add (const 1)).pow (Fintype.card σ)).mono fun _ => Mon.card_le ..

end Grows

private lemma pow_lt_exp (C : ℕ) : ∀ᶠ s : ℕ in atTop, ((s ^ C : ℕ) : ℝ) < Real.exp s := by
  have h := (Real.tendsto_exp_div_pow_atTop C).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with s hs hp
  rw [Function.comp_apply, lt_div_iff₀ (by positivity), one_mul] at hs
  rwa [Nat.cast_pow]

/-! ### Preparation of model -/

variable [DecidableEq ν]





end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
