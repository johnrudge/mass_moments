module

public import Problem26.S4.CubeStokes

/-!
# S4: face embeddings; smooth Stokes; the order-0 bound on one tile
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace Problem26.S4

variable {n N : ℕ}

/-- The linear part of the face embedding. -/
def faceL (i : Fin (n + 1)) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => Fin.insertNth (α := fun _ => ℝ) i 0 y
      map_add' := by
        intro x y
        ext k
        induction k using Fin.succAboveCases i with
        | x => simp
        | p k => simp
      map_smul' := by
        intro r x
        ext k
        induction k using Fin.succAboveCases i with
        | x => simp
        | p k => simp }

lemma faceL_apply (i : Fin (n + 1)) (y : Fin n → ℝ) :
    faceL i y = Fin.insertNth (α := fun _ => ℝ) i 0 y := rfl

lemma face_eq (i : Fin (n + 1)) (ε : ℝ) (y : Fin n → ℝ) :
    face i ε y = Fin.insertNth (α := fun _ => ℝ) i ε 0 + faceL i y := by
  ext k
  rw [face, Pi.add_apply, faceL_apply]
  induction k using Fin.succAboveCases i with
  | x => simp
  | p k => simp

lemma hasFDerivAt_face (i : Fin (n + 1)) (ε : ℝ) (y : Fin n → ℝ) :
    HasFDerivAt (face i ε) (faceL i) y := by
  have : face i ε = fun y => Fin.insertNth (α := fun _ => ℝ) i ε 0 + faceL i y :=
    funext (face_eq i ε)
  rw [this]
  exact (faceL i).hasFDerivAt.const_add _

lemma contDiff_face (i : Fin (n + 1)) (ε : ℝ) : ContDiff ℝ ⊤ (face i ε) := by
  have : face i ε = fun y => Fin.insertNth (α := fun _ => ℝ) i ε 0 + faceL i y :=
    funext (face_eq i ε)
  rw [this]
  exact contDiff_const.add (faceL i).contDiff

lemma faceL_single (i : Fin (n + 1)) (j : Fin n) :
    faceL i (Pi.single j 1) = Pi.single (i.succAbove j) 1 := by
  ext k
  rw [faceL_apply]
  induction k using Fin.succAboveCases i with
  | x => simp [Fin.insertNth_apply_same, Pi.single_apply, (Fin.succAbove_ne i j).symm]
  | p k =>
    simp only [Fin.insertNth_apply_succAbove, Pi.single_apply, (Fin.succAbove_right_injective).eq_iff]

lemma face_mem_cube {i : Fin (n + 1)} {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) {y : Fin n → ℝ}
    (hy : y ∈ Cube n) : face i ε y ∈ Cube (n + 1) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · induction k using Fin.succAboveCases i with
    | x => simp [face, Fin.insertNth_apply_same, hε.1]
    | p k => simpa [face, Fin.insertNth_apply_succAbove] using hy.1 k
  · induction k using Fin.succAboveCases i with
    | x => simp [face, Fin.insertNth_apply_same, hε.2]
    | p k => simpa [face, Fin.insertNth_apply_succAbove] using hy.2 k

lemma fderiv_comp_face_single {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} {i : Fin (n + 1)} {ε : ℝ}
    {y : Fin n → ℝ} (hΦ : DifferentiableAt ℝ Φ (face i ε y)) (j : Fin n) :
    fderiv ℝ (Φ ∘ face i ε) y (Pi.single j 1) = fderiv ℝ Φ (face i ε y) (Pi.single (i.succAbove j) 1) := by
  rw [fderiv_comp y hΦ (hasFDerivAt_face i ε y).differentiableAt, (hasFDerivAt_face i ε y).fderiv,
    ContinuousLinearMap.comp_apply, faceL_single]

lemma volume_real_cube (d : ℕ) : volume.real (Cube d) = 1 := by
  simp [Measure.real, Real.volume_Icc_pi]

/-- Smooth Stokes with the genuine face integrands. -/
theorem cube_stokes_smooth {ψ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (hψ : ContDiff ℝ 2 ψ)
    {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ 1 a) (c : Fin n → Fin N) :
    ∫ u in Cube (n + 1), Tint ψ a c u = bdry (Fint ψ a c) := by
  rw [cube_stokes hψ.contDiffOn ha c, bdry, bdry]
  have hd : ∀ x, DifferentiableAt ℝ ψ x := fun x => hψ.differentiable (by norm_num) x
  have key : ∀ i : Fin (n + 1), ∀ ε ∈ Icc (0 : ℝ) 1, ∀ y ∈ Cube n,
      FintW ψ a c i ε y = Fint ψ a c i ε y := by
    intro i ε hε y hy
    simp only [FintW, Fint, J_eq_detForm, fderiv_comp_face_single (hd _),
      (hd _).fderivWithin (uniqueDiffOn_cube _ _ (face_mem_cube hε hy))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun measurableSet_Icc (key i 1 ⟨zero_le_one, le_rfl⟩),
    setIntegral_congr_fun measurableSet_Icc (key i 0 ⟨le_rfl, zero_le_one⟩)]

/-- Bound on `bdry` from a pointwise bound of the face integrands. -/
lemma norm_bdry_le {F : Fin (n + 1) → ℝ → (Fin n → ℝ) → ℂ} {C : ℝ}
    (hF : ∀ i, ∀ ε ∈ ({0, 1} : Set ℝ), ∀ y ∈ Cube n, ‖F i ε y‖ ≤ C) :
    ‖bdry F‖ ≤ (n + 1) * (2 * C) := by
  have hfin : volume (Cube n) < ⊤ := (isCompact_cube n).measure_lt_top
  have h1 : ∀ i ε, ε ∈ ({0, 1} : Set ℝ) → ‖∫ y in Cube n, F i ε y‖ ≤ C := fun i ε hε => by
    simpa [volume_real_cube] using norm_setIntegral_le_of_norm_le_const hfin (hF i ε hε)
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i : Fin (n + 1), ‖(-1 : ℂ) ^ (i : ℕ) *
      ((∫ y in Cube n, F i 1 y) - ∫ y in Cube n, F i 0 y)‖ ≤ 2 * C := by
    intro i
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_sub_le _ _).trans ?_
    linarith [h1 i 1 (by simp), h1 i 0 (by simp)]
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  simp

/-- **Order-0 bound on one tile**: `|∫ Tint ψ a c| ≤ M · sup_{ψ(cube)} |a|`, `M` independent of `a`. -/
theorem cube_bound {ψ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (hψ : ContDiffOn ℝ 2 ψ (Cube (n + 1)))
    (c : Fin n → Fin N) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a : (Fin N → ℝ) → ℂ, ContDiff ℝ 1 a → ∀ A : ℝ,
      (∀ x ∈ ψ '' Cube (n + 1), ‖a x‖ ≤ A) → ‖∫ u in Cube (n + 1), Tint ψ a c u‖ ≤ M * A := by
  have hD := hψ.continuousOn_fderivWithin (uniqueDiffOn_cube _) (by norm_num)
  obtain ⟨K, hK⟩ := (isCompact_cube (n + 1)).exists_bound_of_continuousOn hD
  set K' := max K 0
  refine ⟨(n + 1) * (2 * (‖detForm c‖ * K' ^ n)), by positivity, fun a ha A hA => ?_⟩
  rw [cube_stokes hψ ha c]
  have hb : ∀ i, ∀ ε ∈ ({0, 1} : Set ℝ), ∀ y ∈ Cube n,
      ‖FintW ψ a c i ε y‖ ≤ A * (‖detForm c‖ * K' ^ n) := by
    intro i ε hε y hy
    have hε' : ε ∈ Icc (0 : ℝ) 1 := by
      rcases hε with rfl | rfl <;> simp
    have hm := face_mem_cube (i := i) hε' hy
    rw [FintW, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hA _ ⟨_, hm, rfl⟩) ?_ (abs_nonneg _) ((norm_nonneg _).trans (hA _ ⟨_, hm, rfl⟩))
    rw [← Real.norm_eq_abs]
    refine ((detForm c).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc ∏ j : Fin n, ‖fderivWithin ℝ ψ (Cube (n + 1)) (face i ε y) (Pi.single (i.succAbove j) 1)‖
        ≤ ∏ _j : Fin n, K' := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
          refine ((fderivWithin ℝ ψ _ _).le_opNorm _).trans ?_
          rw [Pi.norm_single, norm_one, mul_one]
          exact (hK _ hm).trans (le_max_left _ _)
      _ = K' ^ n := by simp
  have := norm_bdry_le hb
  linarith
