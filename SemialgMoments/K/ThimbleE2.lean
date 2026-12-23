module

public import Problem26.Thimble.E2
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThimbleClaims

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.Thimble.E2`. -/

open MeasureTheory MvPolynomial Set Filter Topology
open OAI.NumberTheory.Transcendence Geo

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.Thimble Problem26
namespace SemialgMoments.K

variable {n : ℕ}

private def colMap' {m : ℕ} (y : Fin m → ℂ) : (Fin m → ℝ) →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (y i)

private lemma colMap'_apply {m : ℕ} (y : Fin m → ℂ) (x) : colMap' y x = ∑ i, x i • y i := by
  simp [colMap']

private lemma colMap'_e {m : ℕ} (y : Fin m → ℂ) (i) : colMap' y (Pi.single i 1) = y i := by
  simp [colMap'_apply, Pi.single_apply]

/-- Copy of `KZ.sa_partials` (`MumfordTate/KZ/CellReverse.lean` in the original OAI library), with
`Pi.single i 1` for `timeVector i`. -/
lemma sa_partials' {m : ℕ} {f : (Fin m → ℝ) → ℂ} (hf : SA kk f) :
    SA kk (fun x i => fderiv ℝ f x (Pi.single i 1)) := by
  let P (x : Fin m → ℝ) (y : Fin m → ℂ) := HasFDerivAt f (colMap' y) x
  have hP : SA kk (fun q : _ × _ => P q.1 q.2) := by
    simp only [P, hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds, colMap'_apply]
    sadef
  refine SA.of_iff (fun x y => P x y ∨ ((¬ ∃ z, P x z) ∧ y = 0)) (by sadef) ?_
  intro x y
  by_cases hd : DifferentiableAt ℝ f x
  · have hd' : P x (fun i => fderiv ℝ f x (Pi.single i 1)) := by
      unfold P
      convert hd.hasFDerivAt using 1
      ext x'
      simp only [colMap'_apply, ← map_smul, ← map_sum]
      congr
      ext i
      simp [Pi.single_apply]
    constructor
    · rintro rfl; exact .inl hd'
    · rintro (py | ⟨h, _⟩)
      · rw [HasFDerivAt.fderiv py]
        exact funext (colMap'_e y)
      exact (h ⟨_, hd'⟩).elim
  · rw [fderiv_zero_of_not_differentiableAt hd]
    have hn (z) : ¬ P x z := fun h => hd ⟨_, h⟩
    simp [hn]
    exact eq_comm

lemma sa_det {X : Type*} [SACoord X] {m : ℕ} {M : X → Fin m → Fin m → ℂ}
    (hM : SA kk M) : SA kk (fun x => Matrix.det (Matrix.of (M x))) := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  sadef

lemma sa_ev {f : MvPolynomial (Fin n) ℂ} (hf : QbarCoeffs f) : SA kk (fun z => ev f z) :=
  SA.mv_eval f SA.self fun d => mem_Qb.1 (hf d)

theorem sa_ev_comp {m : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : QbarCoeffs f)
    {P : (Fin m → ℝ) → (Fin n → ℂ)} (hP : SA kk P) : SA kk (fun u => ev f (P u)) :=
  (sa_ev hf).comp hP

end SemialgMoments.K

end
