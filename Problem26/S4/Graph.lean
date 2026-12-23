module

public import Problem26.S4.Algebra

/-!
# S4: the base case of the graph trick, and the reduction to graphs
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Problem26.S4

variable {d d' n N : ℕ}

lemma J_hcomp {Ψ : (Fin d → ℝ) → (Fin N → ℝ)} {g : (Fin d → ℝ) → (Fin d' → ℝ)} {h : Fin d' → Fin N}
    (hh : ∀ u j, Ψ u (h j) = g u j) {u : Fin d → ℝ} (hΨ : DifferentiableAt ℝ Ψ u)
    (hg : DifferentiableAt ℝ g u) (σ : Fin d → Fin d') : J Ψ (h ∘ σ) u = J g σ u := by
  unfold J
  congr 1
  ext j i
  exact fderiv_coord (fun u => hh u (σ i)) hΨ hg _

variable {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)}

/-- **Base case**: horizontal index vectors and coefficients depending only on the coordinates. -/
theorem bdef_base (hT : FaceTame Φ) {h : Fin (n + 1) → Fin N} (hh : ∀ u j, Φ u (h j) = u j)
    {q : (Fin (n + 1) → ℝ) → ℂ} (hq : ContDiff ℝ ∞ q) (σ : Fin n → Fin (n + 1)) :
    Bdef Φ (fun w => q (fun j => w (h j))) (h ∘ σ) = 0 := by
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by simp)
  have hqd : ∀ x, DifferentiableAt ℝ q x := fun x => hq1.differentiable (by norm_num) x
  have hsmooth : Bdef (id : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) q σ = 0 := by
    rw [Bdef, cube_stokes_smooth contDiff_id hq1 σ, sub_self]
  rw [← hsmooth]
  have ha' : (fun w : Fin N → ℝ => q (fun j => w (h j))) = q ∘ (projc h) := rfl
  -- interior
  have hint : ∀ u, DifferentiableAt ℝ Φ u → Tint Φ (fun w => q (fun j => w (h j))) (h ∘ σ) u =
      Tint id q σ u := by
    intro u hu
    have hΦh : (fun j => Φ u (h j)) = u := funext (hh u)
    have hda : ∀ l, fderiv ℝ (fun w : Fin N → ℝ => q (fun j => w (h j))) (Φ u) (Pi.single l 1) =
        ∑ j, ((Pi.single l (1 : ℝ) : Fin N → ℝ) (h j)) • fderiv ℝ q u (Pi.single j 1) := by
      intro l
      rw [ha', fderiv_comp _ (hqd _) (projc h).differentiableAt, (projc h).fderiv,
        ContinuousLinearMap.comp_apply]
      have e1 : projc h (Φ u) = u := hΦh
      rw [e1, clm_apply_eq_sum]
      rfl
    simp only [Tint, hda, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    rw [show (Fin.cons (h j) (h ∘ σ) : Fin (n + 1) → Fin N) = h ∘ Fin.cons j σ from
      (Fin.comp_cons h j σ).symm, J_hcomp hh hu differentiableAt_id]
    rfl
  -- faces
  have hface : ∀ i ε y, DifferentiableAt ℝ (Φ ∘ face i ε) y →
      Fint Φ (fun w => q (fun j => w (h j))) (h ∘ σ) i ε y = Fint id q σ i ε y := by
    intro i ε y hy
    have hh' : ∀ y j, (Φ ∘ face i ε) y (h j) = face i ε y j := fun y j => hh _ j
    simp only [Fint, J_hcomp hh' hy (hasFDerivAt_face i ε y).differentiableAt]
    congr 1
    · simp only [Function.comp_apply, hh]; rfl
  simp only [Bdef]
  congr 1
  · exact integral_congr_ae (hT.1.2.some.ae_diff.mono fun u hu => hint u hu)
  · simp only [bdry]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    · exact integral_congr_ae ((hT.2 i 1 (by simp)).2.some.ae_diff.mono fun y hy => hface i 1 y hy)
    · exact integral_congr_ae ((hT.2 i 0 (by simp)).2.some.ae_diff.mono fun y hy => hface i 0 y hy)


/-- The graph map `u ↦ (u, Φ u)`. -/
def graph {d : ℕ} (Φ : (Fin d → ℝ) → (Fin N → ℝ)) (u : Fin d → ℝ) : Fin (d + N) → ℝ :=
  Fin.append u (Φ u)

/-- The vertical projection `ℝ^{d+N} → ℝ^N`. -/
def dropL (d : ℕ) : (Fin (d + N) → ℝ) →L[ℝ] (Fin N → ℝ) := projc (Fin.natAdd d)

lemma dropL_apply (d : ℕ) (w : Fin (d + N) → ℝ) (m : Fin N) : dropL d w m = w (Fin.natAdd d m) :=
  rfl

lemma dropL_append (d : ℕ) (u : Fin d → ℝ) (v : Fin N → ℝ) : dropL d (Fin.append u v) = v := by
  funext m; simp [dropL_apply]

lemma J_append {g : (Fin d → ℝ) → (Fin d' → ℝ)} (hg : Differentiable ℝ g)
    (Ψ : (Fin d → ℝ) → (Fin N → ℝ)) (c : Fin d → Fin N) (u : Fin d → ℝ) :
    J (fun u => Fin.append (g u) (Ψ u)) (Fin.natAdd d' ∘ c) u = J Ψ c u := by
  by_cases hΨ : DifferentiableAt ℝ Ψ u
  · have hΓ : DifferentiableAt ℝ (fun u => Fin.append (g u) (Ψ u)) u := by
      refine differentiableAt_pi.2 fun k => ?_
      refine Fin.addCases (fun j => ?_) (fun m => ?_) k
      · simp only [Fin.append_left]
        exact (differentiableAt_pi.1 (hg u)) j
      · simp only [Fin.append_right]
        exact (differentiableAt_pi.1 hΨ) m
    unfold J
    congr 1
    ext j i
    exact fderiv_coord (fun u => Fin.append_right _ _ (c i)) hΓ hΨ _
  · have hΓ : ¬ DifferentiableAt ℝ (fun u => Fin.append (g u) (Ψ u)) u := by
      intro hΓ
      apply hΨ
      have : Ψ = (dropL d') ∘ (fun u => Fin.append (g u) (Ψ u)) := by
        funext u; simp [dropL_append]
      rw [this]
      exact (dropL d').differentiableAt.comp u hΓ
    simp [J, fderiv_zero_of_not_differentiableAt hΓ, fderiv_zero_of_not_differentiableAt hΨ]

/-- **Reduction to graphs**: the Stokes defect of `Φ` equals that of its graph. -/
theorem bdef_graph {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ 1 a) (c : Fin n → Fin N) :
    Bdef (graph Φ) (a ∘ dropL (n + 1)) (Fin.natAdd (n + 1) ∘ c) = Bdef Φ a c := by
  have had : ∀ x, DifferentiableAt ℝ a x := fun x => ha.differentiable (by norm_num) x
  have hfd : ∀ x v, fderiv ℝ (a ∘ dropL (n + 1)) x v = fderiv ℝ a (dropL (n + 1) x) (dropL (n + 1) v) := by
    intro x v
    rw [fderiv_comp _ (had _) (dropL (n + 1)).differentiableAt, (dropL (n + 1)).fderiv]
    rfl
  have hT : ∀ u, Tint (graph Φ) (a ∘ dropL (n + 1)) (Fin.natAdd (n + 1) ∘ c) u = Tint Φ a c u := by
    intro u
    simp only [Tint, hfd]
    rw [Fin.sum_univ_add]
    have h0 : ∀ j : Fin (n + 1), dropL (n + 1) (Pi.single (Fin.castAdd N j) (1 : ℝ)) = 0 := by
      intro j; funext m
      simp only [dropL_apply, Pi.single_apply, Pi.zero_apply]
      rw [if_neg (fun h => by have := congrArg Fin.val h; simp at this; omega)]
    have h1 : ∀ m : Fin N, dropL (n + 1) (Pi.single (Fin.natAdd (n + 1) m) (1 : ℝ)) = Pi.single m 1 := by
      intro m; funext m'; simp [dropL_apply, Pi.single_apply]
    simp only [h0, map_zero, zero_mul, Finset.sum_const_zero, zero_add, h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (Fin.cons (Fin.natAdd (n + 1) m) (Fin.natAdd (n + 1) ∘ c) : Fin (n + 1) → Fin ((n + 1) + N)) =
      Fin.natAdd (n + 1) ∘ Fin.cons m c from (Fin.comp_cons _ m c).symm]
    simp only [graph, dropL_append]
    rw [show (graph Φ) = fun u => Fin.append (id u) (Φ u) from rfl, J_append differentiable_id]
  have hF : ∀ i ε y, Fint (graph Φ) (a ∘ dropL (n + 1)) (Fin.natAdd (n + 1) ∘ c) i ε y = Fint Φ a c i ε y := by
    intro i ε y
    simp only [Fint, Function.comp_apply, graph, dropL_append]
    rw [show (graph Φ ∘ face i ε) = fun y => Fin.append (face i ε y) ((Φ ∘ face i ε) y) from rfl,
      J_append (fun y => (hasFDerivAt_face i ε y).differentiableAt)]
  simp only [Bdef, hT]
  congr 1
  simp only [bdry, hF]

end Problem26.S4
