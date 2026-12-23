module

public import OAI.NumberTheory.Transcendence.Curves.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Varying systems

A `View` gives a principal open and an arithmetic group.
`View.Pan` systems include slots for that group and for Hodge tori along paths.
We specialize (to lenses) and axiomatize pure variations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Curves Groups Arith.Local Matrix
open scoped ComplexOrder

variable {r : ℕ}

abbrev DOpen (f : MvPolynomial (Fin r) ℂ) : Set (Fin r → ℂ) :=
  {x | f.eval x ≠ 0}

/-- The base for varying systems. -/
structure View (f : MvPolynomial (Fin r) ℂ) (a : DOpen f) where
  Γ : Type 1
  [groupΓ : Group Γ]
  [topΓ : TopologicalSpace Γ]
  loop : πpath a a → Γ

namespace View

attribute [instance] groupΓ topΓ

variable {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} (V : View f a)


inductive Port where
  | hod (x : DOpen f) (γ : πpath a x) (t : HT)
  | et (p : Nat.Primes) (g : V.Γ)

/-- Varying system. -/
abbrev Pan := RSys ⊤ V.Port

variable {V} {R : Type} [CommRing R] {s : R →+* ℂ}
variable {n : Type} [DecidableEq n] [Fintype n]



local instance vpFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

def ContinuousEt (X : V.Pan n) : Prop :=
  ∀ p : Nat.Primes, ∃ ρ : V.Γ →* GL n ℚ_[p], Continuous ρ ∧
    ∀ g, GeneralLinearGroup.map (stdEmb p) (ρ g) = X.T (.et p g)

/-- Tate(-w). -/
def line (w : ℤ) : RSys ⊤ HT Unit where
  P := 1
  T t := gl1.symm ((t.1 * t.2) ^ w)





end View
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
