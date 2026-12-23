module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import OAI.NumberTheory.Transcendence.Groups.RSys.Proj
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
public import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.NumberTheory.Transcendence.Groups.RSys.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Groups.Tangent.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Field
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.RSys.ProjTorsor
import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-!
# Weights and unipotent radical

Projection to the graded has unipotent kernel (strictly lowers
weights), identifying the unipotent radical if the graded pieces have
reductive group.

In this setting the group is reductive iff a direct sum of pure objects:
for the forward direction, the graded then tensor-generates.

Assembly step for `GradeTheory`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

universe u

variable {K : IntermediateField ℚ ℂ} {I : Type u}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}
variable {h : HT → I} {w : ℤ}

/-! ## Graded pieces -/





/-! ## Lowering weights -/

/-- A matrix sending each W(w) into W(w-d). -/
def Lowers (X : RSys K I n) (h : HT → I) (d : ℤ) (A : Matrix n n ℂ) : Prop :=
  ∀ w, ∀ v ∈ X.W h w, A *ᵥ v ∈ X.W h (w - d)

variable {A B : Matrix n n ℂ} {d e : ℤ}

lemma lowers_one (X : RSys K I n) (h : HT → I) : X.Lowers h 0 1 :=
  fun _ _ hv => by rwa [one_mulVec, sub_zero]

lemma Lowers.mul (ha : X.Lowers h d A) (hb : X.Lowers h e B) :
    X.Lowers h (d + e) (A * B) := by
  intro w v hv
  rw [← mulVec_mulVec, add_comm, ← sub_sub]
  exact ha _ _ (hb w v hv)

lemma Lowers.pow_of_one (ha : X.Lowers h 1 A) (n : ℕ) :
    X.Lowers h n (A^n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, pow_zero] using X.lowers_one h
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    exact ih.mul ha

lemma Exhausts.zeros (hx : X.Exhausts h) :
    ∃ n : ℕ, ∀ ⦃d : ℤ⦄, n ≤ d → ∀ ⦃A⦄, X.Lowers h d A → A = 0 := by
  obtain ⟨a, ha⟩ := X.exists_W_bot h
  obtain ⟨b, hb⟩ := hx.exists_W_top
  refine ⟨(b - a).toNat, fun d hd A hA => ext_iff_mulVec.mpr fun v => ?_⟩
  rw [zero_mulVec, ← Submodule.mem_bot (R := ℂ)]
  exact (le_trans (X.mono_W h (show b - d ≤ a by omega)) ha.le) (hA b v (hb.ge trivial))

lemma Lowers.isNilpotent (ha : X.Lowers h 1 A) (hx : X.Exhausts h) :
    IsNilpotent A := by
  obtain ⟨n, hn⟩ := hx.zeros
  exact ⟨n, hn le_rfl (ha.pow_of_one n)⟩

variable {g : X.group}

lemma Weights.lowers_zero (hx : X.Weights h) (g : X.group) :
    X.Lowers h 0 g.val.val := by
  intro w v hv
  rw [sub_zero]
  exact (isSub_iff_group.mp (hx.isSub_W w)).2 _ g.prop hv



/-! ## Unipotent radical -/



variable [StructureTheory]




namespace Pred.Weighted

variable {p : Pred K I}







end Pred.Weighted


end OAI.NumberTheory.Transcendence.Groups.RSys
