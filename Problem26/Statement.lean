module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Gasull's Problem 26: the trusted statement (Mathlib only)

This file imports only Mathlib. A reader who wants to know *what* `Problem26.Final` proves
needs to read only this file, Mathlib's definitions, and the `#print axioms` output in `Final.lean`.

`Problem26`: for every `n` and every complex polynomial `f` in `n` variables, if the moments
`∫_{[0,1]^n} f^m dx` vanish for all `m ≥ 1`, then `f = 0`.

Remarks on the formalisation.
* The integral is Mathlib's Bochner integral w.r.t. Lebesgue measure (`volume` on `Fin n → ℝ`, the
  product measure) restricted to the closed cube `Set.Icc 0 1 = [0,1]^n`. The integrand is
  continuous on a compact set, so the integral is a genuine (not "junk") value.
* `n = 0` is included: `Fin 0 → ℝ` is a point of measure `1`, `f` is a constant `c`, and the
  hypothesis for `m = 1` says `c = 0`. So the statement is the intended one for every `n`.
-/

open MeasureTheory

@[expose] public section

namespace Problem26

/-- The `m`-th moment `∫_{[0,1]^n} f(x)^m dx` of a complex polynomial `f` in `n` variables. -/
noncomputable def moment {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (m : ℕ) : ℂ :=
  ∫ x in Set.Icc (0 : Fin n → ℝ) 1, (MvPolynomial.eval (fun i => (x i : ℂ)) f) ^ m

/-- **Gasull's Problem 26 on `[0,1]^n`** for a fixed `n`. -/
def Cube (n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ,
    (∀ m : ℕ, 1 ≤ m →
      ∫ x in Set.Icc (0 : Fin n → ℝ) 1, (MvPolynomial.eval (fun i => (x i : ℂ)) f) ^ m = 0) →
    f = 0

end Problem26

/-- **Gasull's Problem 26, all `n`.** A complex polynomial in `n` variables all of whose moments
`∫_{[0,1]^n} f^m` (`m ≥ 1`) vanish is zero. -/
def Problem26 : Prop :=
  ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℂ),
    (∀ m : ℕ, 1 ≤ m →
      ∫ x in Set.Icc (0 : Fin n → ℝ) 1, (MvPolynomial.eval (fun i => (x i : ℂ)) f) ^ m = 0) →
    f = 0

theorem Problem26.iff_forall_cube : Problem26 ↔ ∀ n, Problem26.Cube n := Iff.rfl

end
