module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs
public import Mathlib.Data.Matrix.Block
public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Basic
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Exchange interface

Counterpart of paper 6 §i16. The central specification here is
`AdmitsSwap`, for one high and a family of low charts (constant
matrices, repeated across the samples). All its high and low models
are given **in base coordinates** as are all norms and errors.

Exchange acts on

* the active clock mask,
* a **slot**: (payload, buffer) × (coarse, carrier).

The position at which to take a gauge consists only of payload and
coarse coordinates. Exchange is to swap payload with carrier at high,
in the gauge frame and up to small faults. A displacement of payload
afterwards can give a desired scalar translation at high, while at low
the same displacement gives *some* affordable scalar translation.

We thus allow nonzero moves even at low. In return the low model for
the exchange itself can be cleaner: in the gauge frame just a filtered
operator (blockwise on the clocks), plus thin rank loss.
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 4

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


namespace Bridge

open Seed

open scoped Kronecker

/-! ## Matrix tools -/

section
variable {m n v k l h R S : Type*}

/-- Take a block by fixing the second component in both row and column. -/
def cut (A : Matrix (m × k) (n × l) R) (i : k) (j : l) : Matrix m n R :=
  A.submatrix (·, i) (·, j)

@[simp] theorem cut_apply (A : Matrix (m × k) (n × l) R) (i j x y) :
    cut A i j x y = A (x, i) (y, j) := rfl

theorem cut_ext {A B : Matrix (m × k) (n × l) R}
    (he : ∀ i j, cut A i j = cut B i j) : A = B :=
  Matrix.ext fun (x, i) (y, j) ↦ congrArg (fun T ↦ T x y) (he i j)

theorem cut_map (A : Matrix (m × k) (n × l) R) (f : R → S) (i j) :
    cut (A.map f) i j = (cut A i j).map f := rfl

theorem cut_zero [Zero R] (i : k) (j : l) :
    cut (0 : Matrix (m × k) (n × l) R) i j = 0 := rfl

theorem cut_add [Add R] (A B : Matrix (m × k) (n × l) R) (i j) :
    cut (A + B) i j = cut A i j + cut B i j := rfl

theorem cut_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι) (A : ι → Matrix (m × k) (n × l) R)
    (i j) :
    cut (∑ t ∈ s, A t) i j = ∑ t ∈ s, cut (A t) i j :=
  Matrix.ext fun x y ↦ by simp [Matrix.sum_apply]

theorem cut_one [Zero R] [One R] [DecidableEq m] [DecidableEq k] (i j : k) :
    cut (1 : Matrix (m × k) (m × k) R) i j = if i = j then 1 else 0 := by
  apply Matrix.ext
  intro x y
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

theorem cut_blockDiagonal [Zero R] [DecidableEq k] (A : k → Matrix m n R) (i j) :
    cut (Matrix.blockDiagonal A) i j = if i = j then A i else 0 := by
  apply Matrix.ext
  intro x y
  rw [cut_apply, Matrix.blockDiagonal_apply]
  split <;> rfl

theorem cut_kronecker [CommSemiring R] (A : Matrix m n R) (B : Matrix k l R) (i j) :
    cut (A ⊗ₖ B) i j = (B i j) • A :=
  Matrix.ext fun x y ↦ mul_comm (A x y) (B i j)

variable [Semiring R] [Fintype n]

theorem cut_mul [Fintype l] (A : Matrix (m × k) (n × l) R) (B : Matrix (n × l) (v × h) R) (i j) :
    cut (A * B) i j = ∑ t, cut A i t * cut B t j := by
  apply Matrix.ext
  intro x y
  simp only [cut_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]

theorem cut_diag_mul [Fintype k] [DecidableEq k] (A : k → Matrix m n R)
    (B : Matrix (n × k) (v × h) R) (i j) :
    cut (Matrix.blockDiagonal A * B) i j = A i * cut B i j := by
  rw [cut_mul, Finset.sum_eq_single i]
  · rw [cut_blockDiagonal, ite_eq_left rfl]
  · intro t _ ht; rw [cut_blockDiagonal, ite_eq_right (Ne.symm ht), Matrix.zero_mul]
  · simp

theorem cut_mul_diag [Fintype l] [DecidableEq l] (A : Matrix (m × k) (n × l) R)
    (B : l → Matrix n v R) (i j) :
    cut (A * Matrix.blockDiagonal B) i j = cut A i j * B j := by
  rw [cut_mul, Finset.sum_eq_single j]
  · rw [cut_blockDiagonal, ite_eq_left rfl]
  · intro t _ ht; rw [cut_blockDiagonal, ite_eq_right ht, Matrix.mul_zero]
  · simp

end

section
variable {m n k l R S : Type} {r s : ℝ}

/-- Factor-rank bound (used over polynomial rings as well as fields). -/
def Factors [Semiring R] (r : ℝ) (A : Matrix m n R) : Prop :=
  ∃ (d : Type) (_ : Fintype d), (Fintype.card d : ℝ) ≤ r ∧
    ∃ (U : Matrix m d R) (V : Matrix d n R), U * V = A

namespace Factors
section
variable [Semiring R] {A B : Matrix m n R}

theorem mono (h : Factors r A) (hle : r ≤ s) : Factors s A :=
  let ⟨d, f, hd, hA⟩ := h; ⟨d, f, hd.trans hle, hA⟩

theorem rows [Fintype m] (A : Matrix m n R) : Factors (Fintype.card m) A := by
  classical exact ⟨m, inferInstance, le_rfl, 1, A, Matrix.one_mul _⟩

theorem cols [Fintype n] (A : Matrix m n R) : Factors (Fintype.card n) A := by
  classical exact ⟨n, inferInstance, le_rfl, A, 1, Matrix.mul_one _⟩

theorem zero : Factors 0 (0 : Matrix m n R) :=
  ⟨Empty, inferInstance, by simp, 0, 0, Matrix.zero_mul _⟩

theorem mul_left [Fintype m] (h : Factors r A) (B : Matrix k m R) :
    Factors r (B * A) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, B * U, V, Matrix.mul_assoc ..⟩

theorem mul_right [Fintype n] (h : Factors r A) (B : Matrix n k R) :
    Factors r (A * B) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, U, V * B, (Matrix.mul_assoc ..).symm⟩

theorem submatrix (h : Factors r A) (i : k → m) (j : l → n) :
    Factors r (A.submatrix i j) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, _, _, Matrix.submatrix_mul_equiv U V i (Equiv.refl d) j⟩

theorem map [Semiring S] (h : Factors r A) (g : R →+* S) :
    Factors r (A.map g) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, _, _, Matrix.map_mul.symm⟩

theorem add (h : Factors r A) (h' : Factors s B) :
    Factors (r + s) (A + B) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  obtain ⟨d', f', hd', U', V', rfl⟩ := h'
  refine ⟨d ⊕ d', inferInstance, ?_, _, _, Matrix.fromCols_mul_fromRows ..⟩
  rw [Fintype.card_sum, Nat.cast_add]
  exact add_le_add hd hd'

end

theorem kronecker [CommSemiring R] {A : Matrix m n R} {B : Matrix k l R}
    (h : Factors r A) (h' : Factors s B) :
    Factors (r * s) (A ⊗ₖ B) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  obtain ⟨d', f', hd', U', V', rfl⟩ := h'
  refine ⟨d × d', inferInstance, ?_, _, _, (Matrix.mul_kronecker_mul ..).symm⟩
  rw [Fintype.card_prod, Nat.cast_mul]
  exact mul_le_mul hd hd' (by positivity) ((Nat.cast_nonneg _).trans hd)

end Factors
end

/-! ## Arithmetic gate height -/

section
open MvPolynomial

variable {m n V : Type*} {b b' : ℝ} {d d' : qbar}

/-- Denominator budget. -/
structure Den (b : ℝ) (d : qbar) : Prop where
  ne : d ≠ 0
  integral : IsIntegral ℤ d
  house : ∀ σ : qbar →+* ℂ, ‖σ d‖ ≤ Real.exp b




def House [Fintype m] [Fintype n] (b : ℝ) (A : Matrix m n (MvPolynomial V qbar)) : Prop :=
  ∀ σ : qbar →+* ℂ, ‖A.map (map σ)‖ ≤ Real.exp b



namespace Den

theorem mono (h : Den b d) (hle : b ≤ b') : Den b' d :=
  ⟨h.ne, h.integral, fun σ ↦ (h.house σ).trans (Real.exp_le_exp.mpr hle)⟩

theorem one : Den 0 1 :=
  ⟨one_ne_zero, isIntegral_one, fun σ ↦ by simp⟩

theorem mul (h : Den b d) (h' : Den b' d') : Den (b + b') (d * d') where
  ne := mul_ne_zero h.ne h'.ne
  integral := h.integral.mul h'.integral
  house σ := by
    rw [map_mul, norm_mul, Real.exp_add]
    exact mul_le_mul (h.house σ) (h'.house σ) (norm_nonneg _) (Real.exp_pos _).le

theorem pow (h : Den b d) (e : ℕ) : Den (e * b) (d ^ e) := by
  induction e with
  | zero => simpa using Den.one
  | succ e ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

end Den

end

/-! ## Parameters -/

variable {L : ℕ}











section
variable {Y : Type} [Fintype Y] [DecidableEq Y]


end



/-! ## Positions and slot labels -/

/-- Data chosen at fixed stage, before sending sample sizes to infinity. -/
structure Tiles where
  P : Type -- payload (also carrier)
  D : Type -- coarse label
  Start : Type
  [finP : Fintype P]
  [finD : Fintype D]
  [finStart : Fintype Start]
  [decP : DecidableEq P]
  [decD : DecidableEq D]
  [neD : Nonempty D]
  [neStart : Nonempty Start]
  start : Start ↪ P
  score : P → ℂ
  inj : Function.Injective (score ∘ start)

namespace Tiles

attribute [instance] finP finD finStart decP decD neD neStart

variable (t : Tiles)

instance : Nonempty t.P := Nonempty.map t.start inferInstance


abbrev Pos := t.P × t.D

abbrev Track := t.D × t.P









end Tiles

/-! ## Exchange specification -/

variable {n τ : Type} [Fintype n]

section
variable (t : Tiles) {Y : Type} [Fintype Y] [DecidableEq Y]




variable {t} (s : ℕ)


variable (t Y)


variable {t p Y e s}


end

open Filter


end Bridge
end OAI.NumberTheory.Transcendence.CurvePeriods
