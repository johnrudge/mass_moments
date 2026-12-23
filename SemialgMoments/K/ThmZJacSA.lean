module

public import Problem26.ThmZ.JacSA
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZStatement

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.JacSA`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence Filter Topology Set Geo
open_orig OAI.NumberTheory.Transcendence.Rect

variable {X : Type*} [SACoord X]

lemma sa_deriv {F : X → ℝ → ℝ} (hF : SA kk (fun p : X × ℝ => F p.1 p.2))
    {a : X → ℝ} (ha : SA kk a) : SA kk (fun x => deriv (F x) (a x)) := by
  refine SA.of_iff (fun x d => HasDerivAt (F x) d (a x) ∨
    ((¬ ∃ d', HasDerivAt (F x) d' (a x)) ∧ d = 0)) ?_ (fun x d => deriv_eq_iff)
  simp only [hasDerivAt_iff_eps]
  sadef

variable {N : ℕ}

lemma sa_pd {f : BoxSpace N → ℝ} (hf : SA kk f) (j : Fin N) : SA kk (pd f j) := by
  have hu : SA kk (fun p : BoxSpace N × ℝ => Function.update p.1 j p.2) := by
    apply SA.pi
    intro l
    simp only [Function.update_apply]
    sadef
  exact sa_deriv (F := fun x s => f (Function.update x j s)) (hf.comp hu) (SA.self.app j)

lemma jac_eq_det_pd {τ : MapBox N} (h : Chart τ) {x : BoxSpace N} (hx : x ∈ box) :
    jac τ x = (Matrix.of fun i j => pd (fun y => τ y i) j x).det := by
  rw [← jm_det]
  congr 1
  ext i j
  rw [jm_apply (h.deriv hx)]
  rfl

lemma sa_det {f : X → Matrix (Fin N) (Fin N) ℝ} (hf : ∀ i j, SA kk (fun x => f x i j)) :
    SA kk (fun x => (f x).det) := by
  simp only [Matrix.det_apply']
  sadef

lemma jac_sa_on_box {τ : MapBox N} (h : Chart τ) :
    ∃ J : BoxSpace N → ℝ, SA kk J ∧ EqOn (jac τ) J box :=
  ⟨_, sa_det (f := fun x => Matrix.of fun i j => pd (fun y => τ y i) j x)
    (fun i j => by simpa using sa_pd ((SA.self.app i).comp h.sa) j),
   fun _ hx => jac_eq_det_pd h hx⟩

end SemialgMoments.K.ThmZ
