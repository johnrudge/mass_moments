module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# S4: definitions for Stokes' theorem for continuous maps of the unit cube

Pull-backs of the constant-coefficient forms `a · dw_{c 0} ∧ … ∧ dw_{c (d-1)}` on `ℝ^N` by a
(possibly non-smooth) map `Φ : ℝ^d → ℝ^N` are written with `fderiv` (which is `0` where `Φ` is not
differentiable). The files in this directory prove Stokes' theorem for continuous semialgebraic maps
(`stokesSA`; paper, Theorem 11.1) and the form of it used for the thimble (`s4Stokes`; paper,
Proposition 11.5).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Problem26.S4

variable {n d N : ℕ}

/-- The closed unit cube `[0,1]^d`. -/
abbrev Cube (d : ℕ) : Set (Fin d → ℝ) := Icc 0 1

/-- The Jacobian minor `det (∂Φ_{c i}/∂u_j)` (rows: directions `j`, columns: slots `i`). -/
def J (Φ : (Fin d → ℝ) → (Fin N → ℝ)) (c : Fin d → Fin N) (u : Fin d → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun j i => fderiv ℝ Φ u (Pi.single j 1) (c i))

/-- Pull-back of `d(a · dw_c)` by `Φ`, evaluated on the standard frame. -/
def Tint (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (a : (Fin N → ℝ) → ℂ) (c : Fin n → Fin N)
    (u : Fin (n + 1) → ℝ) : ℂ :=
  ∑ l : Fin N, fderiv ℝ a (Φ u) (Pi.single l 1) * (J Φ (Fin.cons l c) u : ℂ)

/-- The face embedding `y ↦ (y_0, …, y_{i-1}, ε, y_i, …)`. -/
def face (i : Fin (n + 1)) (ε : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i ε y

/-- Pull-back of `a · dw_c` to the face `(i, ε)`. -/
def Fint (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (a : (Fin N → ℝ) → ℂ) (c : Fin n → Fin N)
    (i : Fin (n + 1)) (ε : ℝ) (y : Fin n → ℝ) : ℂ :=
  a (Φ (face i ε y)) * (J (Φ ∘ face i ε) c y : ℂ)

/-- Boundary term `∑_i (-1)^i (∫_{x_i = 1} − ∫_{x_i = 0})` for a family of face integrands. -/
def bdry (F : Fin (n + 1) → ℝ → (Fin n → ℝ) → ℂ) : ℂ :=
  ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) *
    ((∫ y in Cube n, F i 1 y) - ∫ y in Cube n, F i 0 y)

/-- The Stokes defect `∫_cube Φ^*(d(a dw_c)) − ∫_{∂ cube} Φ^*(a dw_c)`. -/
def Bdef (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (a : (Fin N → ℝ) → ℂ) (c : Fin n → Fin N) : ℂ :=
  (∫ u in Cube (n + 1), Tint Φ a c u) - bdry (Fint Φ a c)

/-- The constant form `dw_{c 0} ∧ … ∧ dw_{c (n-1)}` as a continuous alternating map. -/
def detForm (c : Fin n → Fin N) : (Fin N → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating).compLinearMap (LinearMap.funLeft ℝ ℝ c) with
    cont := by
      change Continuous fun v : Fin n → Fin N → ℝ => Matrix.det (fun j i => v j (c i))
      exact Continuous.matrix_det (by fun_prop) }

lemma detForm_apply (c : Fin n → Fin N) (v : Fin n → Fin N → ℝ) :
    detForm c v = Matrix.det (Matrix.of fun j i => v j (c i)) := rfl

lemma J_eq_detForm (Φ : (Fin d → ℝ) → (Fin N → ℝ)) (c : Fin d → Fin N) (u : Fin d → ℝ) :
    J Φ c u = detForm c (fun j => fderiv ℝ Φ u (Pi.single j 1)) := rfl

end Problem26.S4
