module

public import Problem26.S4.BAlg
public import Problem26.S4.Corner
public import Problem26.S4.Approx

/-!
# S4: pointwise algebra for the graph trick

* `J_perm`: alternation of `J` in the index vector;
* `tint_hess`: `∑_l Tint Φ (∂_l b) (l :: c') = 0` pointwise (`d d = 0` on the tile);
* `fderiv_coord`: derivative of a coordinate that equals a known function.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Problem26.S4

variable {d n m N : ℕ}

lemma J_perm (Φ : (Fin d → ℝ) → (Fin N → ℝ)) (c : Fin d → Fin N) (σ : Equiv.Perm (Fin d))
    (u : Fin d → ℝ) : J Φ (c ∘ σ) u = (Equiv.Perm.sign σ : ℝ) * J Φ c u := by
  rw [J, J, ← Matrix.det_permute']
  rfl

lemma J_swap01 (Φ : (Fin (m + 2) → ℝ) → (Fin N → ℝ)) (l l' : Fin N) (c' : Fin m → Fin N)
    (u : Fin (m + 2) → ℝ) :
    J Φ (Fin.cons l' (Fin.cons l c')) u = - J Φ (Fin.cons l (Fin.cons l' c')) u := by
  have : (Fin.cons l' (Fin.cons l c') : Fin (m + 2) → Fin N) =
      (Fin.cons l (Fin.cons l' c')) ∘ Equiv.swap 0 1 := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · refine Fin.cases ?_ (fun k => ?_) k
      · simp
      · simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (by intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ h))]
        simp
  rw [this, J_perm, Equiv.Perm.sign_swap zero_ne_one]
  simp

/-- `d d = 0` on the tile, pointwise: symmetric Hessian against an alternating determinant. -/
lemma tint_hess {b : (Fin N → ℝ) → ℂ} (hb : ContDiff ℝ 2 b)
    (Φ : (Fin (m + 2) → ℝ) → (Fin N → ℝ)) (c' : Fin m → Fin N) (u : Fin (m + 2) → ℝ) :
    ∑ l, Tint Φ (fun x => fderiv ℝ b x (Pi.single l 1)) (Fin.cons l c') u = 0 := by
  have hd : ∀ y, DifferentiableAt ℝ (fderiv ℝ b) y := fun y =>
    ((hb.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  have hH : ∀ l l' : Fin N, fderiv ℝ (fun x => fderiv ℝ b x (Pi.single l 1)) (Φ u) (Pi.single l' 1) =
      fderiv ℝ (fderiv ℝ b) (Φ u) (Pi.single l 1) (Pi.single l' 1) := by
    intro l l'
    rw [fderiv_clm_apply (hd _) (differentiableAt_const _)]
    have hs := (hb.contDiffAt (x := Φ u)).isSymmSndFDerivAt (by simp)
    simp [hs (Pi.single l 1) (Pi.single l' 1)]
  set H : Fin N → Fin N → ℂ := fun l l' => fderiv ℝ (fderiv ℝ b) (Φ u) (Pi.single l 1) (Pi.single l' 1)
  have hsym : ∀ l l', H l l' = H l' l := fun l l' =>
    ((hb.contDiffAt (x := Φ u)).isSymmSndFDerivAt (by simp)) _ _
  set S := ∑ l, Tint Φ (fun x => fderiv ℝ b x (Pi.single l 1)) (Fin.cons l c') u with hS
  have hS' : S = ∑ l, ∑ l', H l l' * (J Φ (Fin.cons l' (Fin.cons l c')) u : ℂ) := by
    simp only [hS, Tint, hH]
    rfl
  have h2 : S = -S := by
    conv_rhs => rw [hS', Finset.sum_comm]
    rw [hS', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [J_swap01, hsym]
    push_cast
    ring
  have : (2 : ℂ) * S = 0 := by linear_combination h2
  simpa using this

lemma clm_apply_eq_sum' {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (L : (Fin N → ℝ) →L[ℝ] F) (v : Fin N → ℝ) : L v = ∑ l, v l • L (Pi.single l 1) :=
  clm_apply_eq_sum L v

/-- If a coordinate of `Φ` equals a coordinate of a differentiable `g`, so does its derivative. -/
lemma fderiv_coord {N' : ℕ} {Φ : (Fin d → ℝ) → (Fin N → ℝ)} {g : (Fin d → ℝ) → (Fin N' → ℝ)}
    {k : Fin N} {k' : Fin N'} (hk : ∀ u, Φ u k = g u k') {u : Fin d → ℝ} (hΦ : DifferentiableAt ℝ Φ u)
    (hg : DifferentiableAt ℝ g u) (v : Fin d → ℝ) : fderiv ℝ Φ u v k = fderiv ℝ g u v k' := by
  have h1 : HasFDerivAt (fun u => Φ u k) ((ContinuousLinearMap.proj k).comp (fderiv ℝ Φ u)) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) k).hasFDerivAt.comp u hΦ.hasFDerivAt
  have h2 : HasFDerivAt (fun u => g u k') ((ContinuousLinearMap.proj k').comp (fderiv ℝ g u)) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N' => ℝ) k').hasFDerivAt.comp u hg.hasFDerivAt
  have e : (fun u => Φ u k) = fun u => g u k' := funext hk
  rw [e] at h1
  have := congrArg (fun L => L v) (h1.unique h2)
  simpa using this

end Problem26.S4
