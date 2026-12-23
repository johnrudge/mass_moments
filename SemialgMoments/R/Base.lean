module

public import Problem26.Claims
public import SemialgMoments.R.Open
public import OAI.NumberTheory.Transcendence.Geo.SA.Points

/-!
# Real parameters: base definitions

The files in `SemialgMoments/R/` are versions of the geometric files with `Geo.SA Set.univ`
(semialgebraic over `ℝ`, all real parameters allowed) in place of `Geo.SA ∅`. The field `ℚ̄` of
algebraic numbers is replaced by the field `Qb` of definable constants, which is all of `ℂ`; the
corresponding side conditions are therefore trivially true, and are kept only so that the proofs
stay parallel.
-/

open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.R

/-- The definable constants: all of `ℂ`. -/
def Qb : IntermediateField ℚ ℂ := ⊤

theorem mem_Qb (z : ℂ) : z ∈ Qb := IntermediateField.mem_top

/-- The coefficients lie in `Qb` (always true). -/
def QbarCoeffs {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Prop := ∀ d, f.coeff d ∈ Qb

theorem qbarCoeffs {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : QbarCoeffs f := fun _ => mem_Qb _

/-- Every real number is a constant. -/
theorem constR (x : ℝ) : Geo.SA.Const Set.univ x := Geo.SA.of_mem (Set.mem_univ x)

/-- Quantifier elimination over `ℝ`. -/
theorem qf_univ [Geo.SA.QE] {ι : Type*} {p : (ι → ℝ) → Prop} (hp : Geo.SA Set.univ p) :
    Geo.SA.QF (RingHom.id ℝ) p := hp.qf_of_mem fun x _ => ⟨x, rfl⟩

/-- Every complex number is a constant. -/
theorem constC (z : ℂ) : Geo.SA.Const Set.univ z := by
  have h1 := constR z.re
  have h2 := constR z.im
  have h3 : Geo.SA.Const Set.univ Complex.I :=
    Geo.SA.complex_alg (.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))
  rw [← Complex.re_add_im z]
  exact (Geo.SA.ofReal h1).add ((Geo.SA.ofReal h2).mul h3)

end SemialgMoments.R

end
