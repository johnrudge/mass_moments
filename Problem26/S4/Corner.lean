module

public import Problem26.S4.Defs

/-!
# S4: cancellation of codimension-two faces of the cube (`∂∂ = 0`)
-/

@[expose] public section
noncomputable section

namespace Problem26.S4

variable {m : ℕ}

lemma succAbove_comm (i j : Fin (m + 1)) (h : i ≤ j) (k : Fin m) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  rw [Fin.le_def] at h
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all <;> omega

lemma face_comm (i j : Fin (m + 1)) (h : i ≤ j) (ε ε' : ℝ) :
    face i.castSucc ε ∘ face j ε' = face j.succ ε' ∘ face i ε := by
  funext z
  simp only [Function.comp_apply, face]
  have hij : i.castSucc < j.succ := by
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; rw [Fin.le_def] at h; omega
  ext k
  induction k using Fin.succAboveCases j.succ with
  | x =>
    have : i.castSucc.succAbove j = j.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.castSucc_le_castSucc_iff]; exact h)
    rw [← this, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, this,
      Fin.insertNth_apply_same]
  | p k =>
    rw [Fin.insertNth_apply_succAbove]
    induction k using Fin.succAboveCases i with
    | x =>
      rw [Fin.succAbove_of_castSucc_lt _ _ hij, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    | p k =>
      rw [succAbove_comm i j h, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_succAbove]


/-- Face value and sign attached to a Boolean. -/
def bv (b : Bool) : ℝ := if b then 1 else 0
def bs (b : Bool) : ℂ := if b then 1 else -1

/-- The involution pairing the two descriptions of each codimension-two face. -/
def cinv (x : Fin (m + 2) × Fin (m + 1) × Bool × Bool) : Fin (m + 2) × Fin (m + 1) × Bool × Bool :=
  if h : (x.1 : ℕ) ≤ x.2.1 then
    (x.2.1.succ, x.1.castLT (by have := x.2.1.isLt; omega), x.2.2.2, x.2.2.1)
  else
    (x.2.1.castSucc, x.1.pred (by intro h0; rw [h0] at h; simp at h), x.2.2.2, x.2.2.1)

lemma cinv_cinv (x : Fin (m + 2) × Fin (m + 1) × Bool × Bool) : cinv (cinv x) = x := by
  obtain ⟨i, j, b, b'⟩ := x
  by_cases h : (i : ℕ) ≤ j
  · have h2 : ¬ ((j.succ : Fin (m + 2)) : ℕ) ≤ (i.castLT (by have := j.isLt; omega) : Fin (m + 1)) := by
      simp; omega
    simp only [cinv, h, h2, dite_true, dite_false]
    ext <;> simp
  · have h2 : ((j.castSucc : Fin (m + 2)) : ℕ) ≤ (i.pred (by intro h0; rw [h0] at h; simp at h) : Fin (m + 1)) := by
      simp; omega
    simp only [cinv, h, h2, dite_true, dite_false]
    ext <;> simp

/-- **`∂∂ = 0`** for the unit cube: the signed sum over codimension-two faces vanishes. -/
theorem corner (Q : ((Fin m → ℝ) → (Fin (m + 2) → ℝ)) → ℂ) :
    ∑ i : Fin (m + 2), (-1 : ℂ) ^ (i : ℕ) *
      ((∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * (Q (face i 1 ∘ face j 1) - Q (face i 1 ∘ face j 0))) -
        ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * (Q (face i 0 ∘ face j 1) - Q (face i 0 ∘ face j 0))) =
      0 := by
  set A : Fin (m + 2) × Fin (m + 1) × Bool × Bool → ℂ := fun x =>
    (-1 : ℂ) ^ (x.1 : ℕ) * (-1 : ℂ) ^ (x.2.1 : ℕ) * bs x.2.2.1 * bs x.2.2.2 *
      Q (face x.1 (bv x.2.2.1) ∘ face x.2.1 (bv x.2.2.2)) with hA
  have hsum : ∑ i : Fin (m + 2), (-1 : ℂ) ^ (i : ℕ) *
      ((∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * (Q (face i 1 ∘ face j 1) - Q (face i 1 ∘ face j 0))) -
        ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * (Q (face i 0 ∘ face j 1) - Q (face i 0 ∘ face j 0))) =
      ∑ x, A x := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hA, bs, bv, ite_true, ite_false,
      Bool.false_eq_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  refine Finset.sum_ninvolution cinv (fun x => ?_) (fun x _ => ?_) (fun _ => Finset.mem_univ _)
    cinv_cinv
  · obtain ⟨i, j, b, b'⟩ := x
    by_cases h : (i : ℕ) ≤ j
    · have hc : cinv (i, j, b, b') = (j.succ, i.castLT (by have := j.isLt; omega), b', b) := by
        simp [cinv, h]
      have hf := face_comm (i.castLT (by have := j.isLt; omega)) j (by rw [Fin.le_def]; simpa using h)
        (bv b) (bv b')
      simp only [Fin.castSucc_castLT] at hf
      simp only [hc, hA, ← hf, Fin.val_succ, Fin.val_castLT, pow_succ]
      ring
    · have hc : cinv (i, j, b, b') =
          (j.castSucc, i.pred (by intro h0; rw [h0] at h; simp at h), b', b) := by
        simp [cinv, h]
      have hf := face_comm j (i.pred (by intro h0; rw [h0] at h; simp at h))
        (by rw [Fin.le_def]; simp; omega) (bv b') (bv b)
      simp only [Fin.succ_pred] at hf
      have hi : (i : ℕ) = ((i.pred (by intro h0; rw [h0] at h; simp at h) : Fin (m + 1)) : ℕ) + 1 := by
        simp; omega
      have hp : (-1 : ℂ) ^ (i : ℕ) =
          (-1 : ℂ) ^ ((i.pred (by intro h0; rw [h0] at h; simp at h) : Fin (m + 1)) : ℕ) * (-1) := by
        rw [← pow_succ, ← hi]
      simp only [hc, hA, hf, Fin.val_castSucc]
      rw [hp]
      ring
  · obtain ⟨i, j, b, b'⟩ := x
    by_cases h : (i : ℕ) ≤ j
    · simp only [cinv, h, dite_true, ne_eq, Prod.mk.injEq, not_and]
      intro h1; exfalso; have := congrArg Fin.val h1; simp at this; omega
    · simp only [cinv, h, dite_false, ne_eq, Prod.mk.injEq, not_and]
      intro h1; exfalso; have := congrArg Fin.val h1; simp at this; omega

end Problem26.S4
