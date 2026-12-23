module

public import Problem26.ThmZ.Statement

/-!
# The Jacobian of an SA chart is SA on the cube

Derivatives are first-order definable (ε-δ), so `x ↦ deriv (F x) (a x)` is SA for SA `F`, `a`;
the Jacobian determinant is a polynomial in the partial derivatives.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence Filter Topology Set Rect Geo

lemma hasDerivAt_iff_eps {f : ℝ → ℝ} {d a : ℝ} :
    HasDerivAt f d a ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, h ≠ 0 → |h| < δ →
        |(f (a + h) - f a) / h - d| < ε := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  simp only [mem_compl_iff, mem_singleton_iff, dist_zero_right, Real.norm_eq_abs,
    Real.dist_eq, smul_eq_mul]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ =>
    forall_congr' fun h => ?_
  rw [div_eq_inv_mul]

lemma deriv_eq_iff {f : ℝ → ℝ} {a d : ℝ} :
    deriv f a = d ↔ HasDerivAt f d a ∨ ((¬ ∃ d', HasDerivAt f d' a) ∧ d = 0) := by
  constructor
  · rintro rfl
    by_cases h : DifferentiableAt ℝ f a
    · exact .inl h.hasDerivAt
    · exact .inr ⟨fun ⟨_, hd⟩ => h hd.differentiableAt, (deriv_zero_of_not_differentiableAt h)⟩
  · rintro (h | ⟨h, rfl⟩)
    · exact h.deriv
    · exact deriv_zero_of_not_differentiableAt fun hd => h ⟨_, hd.hasDerivAt⟩

variable {X : Type*} [SACoord X]

lemma sa_deriv {F : X → ℝ → ℝ} (hF : SA ∅ (fun p : X × ℝ => F p.1 p.2))
    {a : X → ℝ} (ha : SA ∅ a) : SA ∅ (fun x => deriv (F x) (a x)) := by
  refine SA.of_iff (fun x d => HasDerivAt (F x) d (a x) ∨
    ((¬ ∃ d', HasDerivAt (F x) d' (a x)) ∧ d = 0)) ?_ (fun x d => deriv_eq_iff)
  simp only [hasDerivAt_iff_eps]
  sadef

variable {N : ℕ}

/-- Partial derivative `∂_j f`. -/
def pd (f : BoxSpace N → ℝ) (j : Fin N) (x : BoxSpace N) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

lemma sa_pd {f : BoxSpace N → ℝ} (hf : SA ∅ f) (j : Fin N) : SA ∅ (pd f j) := by
  have hu : SA ∅ (fun p : BoxSpace N × ℝ => Function.update p.1 j p.2) := by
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

lemma sa_det {f : X → Matrix (Fin N) (Fin N) ℝ} (hf : ∀ i j, SA ∅ (fun x => f x i j)) :
    SA ∅ (fun x => (f x).det) := by
  simp only [Matrix.det_apply']
  sadef

lemma jac_sa_on_box {τ : MapBox N} (h : Chart τ) :
    ∃ J : BoxSpace N → ℝ, SA ∅ J ∧ EqOn (jac τ) J box :=
  ⟨_, sa_det (f := fun x => Matrix.of fun i j => pd (fun y => τ y i) j x)
    (fun i j => by simpa using sa_pd ((SA.self.app i).comp h.sa) j),
   fun _ hx => jac_eq_det_pd h hx⟩

end Problem26.ThmZ
