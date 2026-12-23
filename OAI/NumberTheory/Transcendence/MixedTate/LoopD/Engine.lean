module

public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.World
public import OAI.NumberTheory.Transcendence.Drive.Defs
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.Normed.Group.Ultra
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Mobile.Machine
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.IrreducibleDef

/-!
# From path-drive gates to period rigidity

We build worlds on the contragredient affine representation (the polynomial
space): the two vertices are identical, comparisons and Galois action induced
by linear transformations. A translation followed by the constant-term
reading allows polynomial evaluation; this supplies enough probes by elementary
interpolation. A single gate for a moderate-complexity representation supplies
all the move matrices, simultaneously at two localization scales.

Combining with the world laws gives both rigidity in the label game and
measures (amplified case).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix MatrixApprox Mobile Arith PolyAction Drive MixedTate.Kalman Filter
open Real (exp log)
open Fintype (card)

namespace Engine

/-! ## Scalar bookkeeping -/

@[expose] public section

/-- Localization budget (ordinary). -/
irreducible_def small (s : ℕ) : ℕ := 2^(s^120)

/-- Localization budget (amplified). We can re-use it for complexity. -/
irreducible_def large (s : ℕ) : ℕ := 2^(s^11000)

/-- Jet length. -/
irreducible_def jets (s : ℕ) (B : ℝ) : ℕ :=
  ⌈precision s * B / exp ((s:ℝ)^100)⌉₊

def cost (ι : Type) [Fintype ι] (d : ℕ) (H : ℝ) : ℝ :=
  d * (card ι + H)


def actionCost (ι : Type) [Fintype ι] (s : ℕ) : ℝ :=
  (s:ℝ) + s + log (card ι) + s + log (card ι)



end

/-! ## Representation costs -/

variable {ι : Type} [Fintype ι] {d : ℕ} {H : ℝ}

lemma cost_nonneg (h : 0 ≤ H) : 0 ≤ cost ι d H := by
  unfold cost
  positivity

lemma card_le_cost (h : 0 ≤ H) :
    (card (Mon ι d) : ℝ) ≤ exp (cost ι d H) := by
  have h' : (d + 1 : ℝ) ^ card ι ≤ exp ((card ι : ℝ)*d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  refine le_trans (by exact_mod_cast Mon.card_le ι d) (h'.trans (Real.exp_le_exp.mpr ?_))
  unfold cost
  rw [mul_comm]
  gcongr
  exact le_add_of_nonneg_right h

lemma le_cost :
    ((card ι + 1) * exp H)^d ≤ exp (cost ι d H) := by
  rw [cost, Real.exp_nat_mul, Real.exp_add]
  gcongr
  exact Real.add_one_le_exp _

variable [DecidableEq ι]



section

omit [Fintype ι] in
lemma blocks {R : Type} [CommRing R] (P : R → Prop) (p0 : P 0) (p1 : P 1)
    {M : Matrix ι ι R} (hM : ∀ i j, P (M i j)) :
    ∀ i j : ι ⊕ ι ⊕ ι, P (fromBlocks M 0 0 1 i j)
  | .inl i, .inl j => hM i j
  | .inl _, .inr _ => p0
  | .inr _, .inl _ => p0
  | .inr i, .inr j => by
    by_cases h : i = j
    · simpa [h] using p1
    · simpa [one_apply, h] using p0






end

/-! ## Spanning probes by evaluating on a grid -/




/-! ## Building the world -/

variable {K : IntermediateField ℚ ℂ}


variable {V : Vertex K ι} {C c s : ℕ} {p : Nat.Primes} {B : ℝ}

namespace Kit

local notation "b" => Mon ι d
local notation "m" => jets s B




















/-! ### Localization -/






end Kit

/-! ## Consequences -/



variable {Q : Prop}





end Engine

open Engine



end OAI.NumberTheory.Transcendence.LoopD
