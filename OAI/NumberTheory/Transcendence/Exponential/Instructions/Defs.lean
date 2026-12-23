module

public import OAI.NumberTheory.Transcendence.Exponential.Braid.Mask
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import OAI.NumberTheory.Transcendence.Arith.Often
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Column instructions

Interface for exponential argument (papers 3/4), at the stage *before*
compiling in the exponential kernel. See paper 4 file 20, word instructions.

`Columns` are arithmetic matrices implementing phase queries into a column
of cells of the board. The implementation depends on the archimedean place,
and uses a common choice of basis, but with a position-dependent exponential
weight attached to each original basis vector.

* At the reference place we require very accurate approximation (up to low rank)
  of an ideal phase query. Each label fuses multiplicatively into an eigenvalue read.
* At saving places no such approximation of phases is required; instead the
  dependency on labels must be constrained through probes and sense-port limited.
  This approximation is needed at still higher precision.

`NoColumn` rules out having both implementations for parameters of interest.
The downstream proof builds *two* arithmetic macro-instructions consulting columns,
paying for changes in the exponent position with exponential jet matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions

open MatrixApprox

section
variable {S : Type*} [Fintype S] [d : DecidableEq S]

/-- Position-dependent preliminary change of basis in the column hypothesis. -/
def flat (β : ℂ) (w : S → ℕ) (l : ℕ) : Coord S S ℂ where
  mat := Matrix.diagonal fun i => (Complex.exp β ^ l) ^ w i
  inv := Matrix.diagonal fun i => ((Complex.exp β ^ l) ^ w i)⁻¹
  mat_inv := by
    intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Complex.exp_ne_zero]
  inv_mat := by
    intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Complex.exp_ne_zero]

end

variable {B : Probe.Board}

/-- Phase of one column read. -/
def colPhase (κ : (ZMod B.n)ˣ) (i : B.Island) (c : B.Col)
    (x : B.Arg i) (r : B.Reads i) : ℂ :=
  ZMod.stdAddChar
    (κ.val * ∑ a : B.Row, ∑ j : B.I i, ((x (a,c) j).val : ZMod B.n) * r (a,c) j)

/-- Family of column instructions in original coordinates, with types of auxiliary and spine
registers for analyzing the implementations over ℂ. -/
structure Columns (B : Probe.Board) where
  S : Type
  [finS : Fintype S]
  [decS : DecidableEq S]
  [neS : Nonempty S]
  wt : S → ℕ
  raw : (i : B.Island) → B.Slot → B.Col → B.Arg i → Matrix S S qbar
  Aux : Type
  Spine : Type
  [finAux : Fintype Aux]
  [finSpine : Fintype Spine]
  [decAux : DecidableEq Aux]
  [decSpine : DecidableEq Spine]
  [neAux : Nonempty Aux]
  [neSpine : Nonempty Spine]

namespace Columns

attribute [instance] finS decS neS finAux finSpine decAux decSpine neAux neSpine

variable (C : Columns B)

abbrev Labels := B.Sig × C.Aux × C.Spine

abbrev Basis := Coord C.Labels C.S ℂ

/-- Gauge at exponent position `l`. -/
def gauge (β : ℂ) (G : C.Basis) (l : ℕ) : C.Basis :=
  G.comp (flat β C.wt l)

/-- Conjugate using the position-dependent gauge. -/
def express (β : ℂ) (G : C.Basis) (i : B.Island) (k : B.Slot)
    (A : Matrix C.S C.S ℂ) : Matrix C.Labels C.Labels ℂ :=
  let g := C.gauge β G (B.pos i k)
  g.change g A

def ideal (pad : B.Pad) (κ : (ZMod B.n)ˣ) (i : B.Island) (k : B.Slot)
    (c : B.Col) (x : B.Arg i) : Matrix C.Labels C.Labels ℂ :=
  Matrix.diagonal (fun z => colPhase κ i c x (B.reads pad i k z.1))

def rankBudget : ℝ := Fintype.card C.S / (B.b : ℝ)^600

/-- Approximate phase queries in a common coordinate system (up to position scaling). -/
def Reference (β : qbar) (D : ℝ) : Prop :=
  ∃ (pad : B.Pad) (κ : (ZMod B.n)ˣ) (G : C.Basis),
    B.Reference pad ∧ G.Small (D / (B.b : ℝ)^600) ∧
    ∀ i k c x, Near C.rankBudget (-(D ^ (0.99 : ℝ)))
      (C.express β G i k ((C.raw i k c x).map (fun a => (a : ℂ))))
      (C.ideal pad κ i k c x)



end Columns

open Filter


end OAI.NumberTheory.Transcendence.Exponential.Instructions
