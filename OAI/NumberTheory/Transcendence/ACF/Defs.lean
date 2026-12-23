module

public import OAI.NumberTheory.Transcendence.Eff.AlgDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import OAI.NumberTheory.Transcendence.Eff.MoreData
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# ACF: effective transfer (interface definitions)

The worlds represent algebraically closed fields equipped with an
interpretation of constant symbols (indexed by qbar).
An effective description of a proposition at such a world consists
of a propositional combination of polynomial equations in the
constant symbols which evaluates there to that proposition.

Uniform descriptions are of particular interest: we can decide in
characteristic zero, compute bounds for spreading to large
characteristic, etc.

In addition to just propositions, we also allow variables and symbolic
descriptions of various kinds of objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ACF

open Effective

structure World where
  K : Type
  [field : Field K]
  [closed : IsAlgClosed K]
  /-- Interpretation of the constant symbols. No constraint. -/
  ι : qbar → K

attribute [instance] World.field World.closed

namespace World

abbrev complex : World := { K := ℂ, ι := Subtype.val }

abbrev alg : World := { K := qbar, ι := id }

abbrev emb {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K) : World :=
  { K := K, ι := ι }

end World

/-- A formula for constructible sets as finite unions of basic pieces
(equations, inequations). -/
abbrev Formula (X : Type) := List (List (MvPolynomial X ℤ) × List (MvPolynomial X ℤ))

def holds {X K : Type} [CommRing K] (φ : Formula X) (v : X → K) : Prop :=
  ∃ c ∈ φ, (∀ f ∈ c.1, MvPolynomial.aeval v f = 0) ∧
    (∀ f ∈ c.2, MvPolynomial.aeval v f ≠ 0)

variable {w : World}

/-- The values of some (initial segment of) variable symbols in a world. -/
structure Scene (w : World) where
  n : ℕ
  vars : Fin n → w.K

namespace Scene

def empty (w : World) : Scene w where
  n := 0
  vars := Fin.elim0

/-- Extension by some more variables. -/
def push (Γ δ : Scene w) : Scene w where
  n := Γ.n + δ.n
  vars := Fin.append Γ.vars δ.vars

def accepts (Γ : Scene w) (x : ℕ → w.K) : Prop :=
  ∀ i, x i.val = Γ.vars i

lemma push_accepts {Γ δ : Scene w} {x : ℕ → w.K}
    (h : (Γ.push δ).accepts x) : Γ.accepts x := by
  intro i
  simpa [push] using h (Fin.castAdd δ.n i)

end Scene

def arity (Γ : Scene w) : ETask := getE Γ.n

/-- A symbolic representation. At a given scene, there is a task for
"giving x". We ask that a solution stays a solution upon adding new
variables to the context. -/
class SRep (w : World) (X : Type) where
  task : Scene w → X → ETask
  weaken : ∀ Γ δ x r, Solves (task Γ x) r → Solves (task (Γ.push δ) x) r

/-- Give a symbolic description in a context. -/
def sd {X : Type} [SRep w X] (Γ : Scene w) (x : X) : ETask :=
  ⟨(SRep.task Γ x).criterion⟩

/-- Constants and variable symbols. -/
abbrev Symbols := qbar ⊕ ℕ

def interp (w : World) (x : ℕ → w.K) : Symbols → w.K := Sum.elim w.ι x

namespace SRep



@[implicit_reducible] def via {X Y : Type} [SRep w Y] (f : X → Y) : SRep w X where
  task Γ x := sd Γ (f x)
  weaken Γ δ x := weaken Γ δ (f x)

instance subtype {X : Type} [SRep w X] (p : X → Prop) : SRep w (Subtype p) :=
  via Subtype.val

instance unit : SRep w Unit where
  task _ _ := idleE
  weaken _ _ _ _ h := h

instance prod {X Y : Type} [SRep w X] [SRep w Y] : SRep w (X × Y) where
  task Γ x := sd Γ x.1 ∧ₑ sd Γ x.2
  weaken Γ δ x _ h := ⟨weaken Γ δ x.1 _ h.1, weaken Γ δ x.2 _ h.2⟩

instance pi {I : Type} [ERep I] {X : I → Type} [∀ i, SRep w (X i)] :
    SRep w ((i : I) → X i) where
  task Γ x := INPUT i, sd Γ (x i)
  weaken Γ δ x _ h i a ha := weaken Γ δ (x i) _ (h i a ha)

instance units {X : Type} [Monoid X] [SRep w X] : SRep w Xˣ where
  task Γ x := sd Γ x.val ∧ₑ sd Γ x⁻¹.val
  weaken Γ δ x _ h := ⟨weaken Γ δ x.val _ h.1, weaken Γ δ x⁻¹.val _ h.2⟩

instance matrix {m n X : Type} [ERep m] [ERep n] [SRep w X] :
    SRep w (Matrix m n X) where
  task Γ x := INPUT i j, sd Γ (x i j)
  weaken Γ δ x _ h i a ha j b hb := weaken Γ δ (x i j) _ (h i a ha j b hb)

instance nat : SRep w ℕ where
  task _ x := getE x
  weaken _ _ _ _ h := h

instance int : SRep w ℤ where
  task _ x := getE x
  weaken _ _ _ _ h := h


end SRep







end OAI.NumberTheory.Transcendence.ACF
