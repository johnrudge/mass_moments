module

public import Problem26.ThmZ.World
public import SemialgMoments.R.Base
public import SemialgMoments.R.ThmZJacSA
public import SemialgMoments.R.ThmZMeas

/-! Real-parameter version (`SA univ` in place of `SA ∅`, real in place of rational or algebraic
coefficients) of the relevant part of `Problem26.ThmZ.World`. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.R.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo
open_orig OAI.NumberTheory.Transcendence.Rect

variable {N : ℕ}

lemma sa_sig : SA Set.univ (sig (N := N)) := by
  unfold sig phi
  sadef

lemma jac_sig_sa : ∃ J : BoxSpace N → ℝ, SA Set.univ J ∧ EqOn (jac sig) J box := by
  refine ⟨_, sa_det (f := fun x => Matrix.of fun i j => pd (fun y => sig y i) j x)
    (fun i j => by simpa using sa_pd ((SA.self.app i).comp sa_sig) j), fun x hx => ?_⟩
  rw [← jm_det]
  congr 1
  ext i j
  rw [jm_apply (sig_differentiableAt hx)]
  rfl

end SemialgMoments.R.ThmZ
