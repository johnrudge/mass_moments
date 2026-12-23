module

public import Problem26.S4.Defs

/-!
# S4: Stokes' theorem on the unit cube for a `C²` map

`cube_stokes`: for `ψ` which is `C²` on the closed cube (e.g. a Gate extension of a chart pull-back)
and `a` of class `C¹`, `∫_cube Tint ψ a c = bdry (FintW ψ a c)`, where the face integrands use
`fderivWithin ψ cube`. Proof: Mathlib's `extDeriv_pullback` and the divergence theorem.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace Problem26.S4

variable {n N : ℕ}

/-- `z ↦ D.smulRight z` as a continuous `ℝ`-linear map. -/
def smulRightL (D : (Fin N → ℝ) [⋀^Fin n]→L[ℝ] ℝ) : ℂ →L[ℝ] ((Fin N → ℝ) [⋀^Fin n]→L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => D.smulRight z
      map_add' := by intro x y; ext v; simp [smul_add]
      map_smul' := by intro r x; ext v; simp; ring }

lemma smulRightL_apply (D : (Fin N → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (z : ℂ) (v : Fin n → Fin N → ℝ) :
    smulRightL D z v = D v • z := rfl

/-- The form `a · dw_c` on `ℝ^N`. -/
def formW (a : (Fin N → ℝ) → ℂ) (c : Fin n → Fin N) (x : Fin N → ℝ) :
    (Fin N → ℝ) [⋀^Fin n]→L[ℝ] ℂ :=
  smulRightL (detForm c) (a x)

lemma formW_apply (a : (Fin N → ℝ) → ℂ) (c : Fin n → Fin N) (x : Fin N → ℝ)
    (v : Fin n → Fin N → ℝ) : formW a c x v = (detForm c v : ℂ) * a x := by
  simp [formW, smulRightL_apply, Complex.real_smul]

lemma clm_apply_eq_sum {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (L : (Fin N → ℝ) →L[ℝ] F) (v : Fin N → ℝ) :
    L v = ∑ l, v l • L (Pi.single l 1) := by
  conv_lhs => rw [show v = ∑ l, v l • Pi.single l (1 : ℝ) by ext; simp [Pi.single_apply]]
  simp [map_sum, map_smul]

lemma extDeriv_formW {a : (Fin N → ℝ) → ℂ} {x : Fin N → ℝ} (ha : DifferentiableAt ℝ a x)
    (c : Fin n → Fin N) (v : Fin (n + 1) → Fin N → ℝ) :
    extDeriv (formW a c) x v =
      ∑ l, fderiv ℝ a x (Pi.single l 1) * (detForm (Fin.cons l c) v : ℂ) := by
  have hd : DifferentiableAt ℝ (formW a c) x :=
    (smulRightL (detForm c)).differentiableAt.comp x ha
  rw [extDeriv_apply hd]
  have h1 : ∀ i : Fin (n + 1), fderiv ℝ (fun x => formW a c x (i.removeNth v)) x (v i) =
      (detForm c (i.removeNth v) : ℂ) * ∑ l, v i l • fderiv ℝ a x (Pi.single l 1) := by
    intro i
    simp only [formW_apply]
    rw [fderiv_const_mul ha, ContinuousLinearMap.smul_apply, clm_apply_eq_sum (fderiv ℝ a x)]
    simp
  simp only [h1]
  have h2 : ∀ l, (detForm (Fin.cons l c) v : ℂ) = ∑ i : Fin (n + 1),
      (-1 : ℂ) ^ (i : ℕ) * (v i l : ℂ) * (detForm c (i.removeNth v) : ℂ) := by
    intro l
    rw [detForm_apply, Matrix.det_succ_column_zero]
    push_cast
    rfl
  simp only [h2, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Complex.real_smul]
  rcases neg_one_pow_eq_or ℝ (i : ℕ) with h | h <;> simp [h] <;> ring


/-- The open unit cube. -/
abbrev OCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi univ fun _ => Ioo 0 1

lemma isOpen_oCube (d : ℕ) : IsOpen (OCube d) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

lemma oCube_subset (d : ℕ) : OCube d ⊆ Cube d := by
  intro x hx
  simp only [OCube, Set.mem_pi, mem_univ, true_implies, mem_Ioo] at hx
  exact ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩

lemma cube_mem_nhds {d : ℕ} {u : Fin d → ℝ} (hu : u ∈ OCube d) : Cube d ∈ 𝓝 u :=
  mem_of_superset ((isOpen_oCube d).mem_nhds hu) (oCube_subset d)

lemma oCube_ae_eq (d : ℕ) : OCube d =ᵐ[volume] Cube d :=
  Measure.univ_pi_Ioo_ae_eq_Icc

lemma uniqueDiffOn_cube (d : ℕ) : UniqueDiffOn ℝ (Cube d) := by
  refine uniqueDiffOn_convex (convex_Icc 0 1) ⟨fun _ => 1 / 2, ?_⟩
  exact interior_maximal (oCube_subset d) (isOpen_oCube d) (by simp [OCube]; norm_num)

lemma isCompact_cube (d : ℕ) : IsCompact (Cube d) := isCompact_Icc

/-- `Tint` with `fderivWithin` on the closed cube (agrees with `Tint` on the open cube). -/
def TintW (ψ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (a : (Fin N → ℝ) → ℂ) (c : Fin n → Fin N)
    (u : Fin (n + 1) → ℝ) : ℂ :=
  ∑ l : Fin N, fderiv ℝ a (ψ u) (Pi.single l 1) *
    (detForm (Fin.cons l c) (fun j => fderivWithin ℝ ψ (Cube (n + 1)) u (Pi.single j 1)) : ℂ)

/-- Face integrand with `fderivWithin` on the closed cube. -/
def FintW (ψ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (a : (Fin N → ℝ) → ℂ) (c : Fin n → Fin N)
    (i : Fin (n + 1)) (ε : ℝ) (y : Fin n → ℝ) : ℂ :=
  a (ψ (face i ε y)) * (detForm c (fun j =>
    fderivWithin ℝ ψ (Cube (n + 1)) (face i ε y) (Pi.single (i.succAbove j) 1)) : ℂ)

lemma tintW_eq {ψ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (a : (Fin N → ℝ) → ℂ) (c : Fin n → Fin N)
    {u : Fin (n + 1) → ℝ} (hu : u ∈ OCube (n + 1)) : TintW ψ a c u = Tint ψ a c u := by
  simp only [TintW, Tint, J_eq_detForm, fderivWithin_of_mem_nhds (cube_mem_nhds hu)]

lemma continuousOn_tintW {ψ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)}
    (hψ : ContDiffOn ℝ 2 ψ (Cube (n + 1))) {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ 1 a)
    (c : Fin n → Fin N) : ContinuousOn (TintW ψ a c) (Cube (n + 1)) := by
  have hD := hψ.continuousOn_fderivWithin (uniqueDiffOn_cube _) (by norm_num)
  have hda : Continuous (fderiv ℝ a) := ha.continuous_fderiv (by norm_num)
  refine continuousOn_finsetSum _ fun l _ => ContinuousOn.mul ?_ ?_
  · exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single l 1)).continuous.comp hda).comp_continuousOn
      hψ.continuousOn
  · refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (map_continuous (detForm (Fin.cons l c))).comp_continuousOn ?_
    exact continuousOn_pi.mpr fun j =>
      (ContinuousLinearMap.apply ℝ (Fin N → ℝ) (Pi.single j 1)).continuous.comp_continuousOn hD

/-- **Stokes on the cube** for a `C²` map (on the closed cube) and a `C¹` coefficient. -/
theorem cube_stokes {ψ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (hψ : ContDiffOn ℝ 2 ψ (Cube (n + 1)))
    {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ 1 a) (c : Fin n → Fin N) :
    ∫ u in Cube (n + 1), Tint ψ a c u = bdry (FintW ψ a c) := by
  set e : Fin (n + 1) → Fin (n + 1) → ℝ := fun j => Pi.single j 1 with he
  set ν : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℂ :=
    fun u => (formW a c (ψ u)).compContinuousLinearMap (fderivWithin ℝ ψ (Cube (n + 1)) u) with hν
  set f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ :=
    fun i u => (-1 : ℂ) ^ (i : ℕ) * ν u (i.removeNth e) with hf
  have hda : ∀ x, DifferentiableAt ℝ a x := fun x => ha.differentiable (by norm_num) x
  have hformd : ∀ x, DifferentiableAt ℝ (formW a c) x :=
    fun x => (smulRightL (detForm c)).differentiableAt.comp x (hda x)
  -- local facts at interior points
  have hloc : ∀ u ∈ OCube (n + 1), DifferentiableAt ℝ ν u ∧
      extDeriv ν u e = Tint ψ a c u := by
    intro u hu
    have hSu := cube_mem_nhds hu
    have hψu : ContDiffAt ℝ 2 ψ u := hψ.contDiffAt hSu
    set ν' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℂ :=
      fun u => (formW a c (ψ u)).compContinuousLinearMap (fderiv ℝ ψ u) with hν'
    have hev : ν =ᶠ[𝓝 u] ν' := by
      filter_upwards [(isOpen_oCube _).mem_nhds hu] with v hv
      simp only [hν, hν', fderivWithin_of_mem_nhds (cube_mem_nhds hv)]
    have hd' : DifferentiableAt ℝ ν' u :=
      ((hformd _).comp u (hψu.differentiableAt (by norm_num))).continuousAlternatingMapCompContinuousLinearMap
        ((hψu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    refine ⟨hd'.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.extDeriv_eq, hν', extDeriv_pullback (hformd _) hψu (by simp)]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, extDeriv_formW (hda _)]
    rfl
  have hD := hψ.continuousOn_fderivWithin (uniqueDiffOn_cube _) (by norm_num)
  have hνapp : ∀ u w, ν u w = (detForm c (fun j => fderivWithin ℝ ψ (Cube (n + 1)) u (w j)) : ℂ) *
      a (ψ u) := by
    intro u w
    simp only [hν, ContinuousAlternatingMap.compContinuousLinearMap_apply, formW_apply]
    rfl
  have Hc : ∀ i, ContinuousOn (f i) (Icc 0 1) := by
    intro i
    simp only [hf, hνapp]
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine (map_continuous (detForm c)).comp_continuousOn ?_
      exact continuousOn_pi.mpr fun j =>
        (ContinuousLinearMap.apply ℝ (Fin N → ℝ) _).continuous.comp_continuousOn hD
    · exact ha.continuous.comp_continuousOn hψ.continuousOn
  have hfd : ∀ u ∈ OCube (n + 1), ∀ i, DifferentiableAt ℝ (f i) u := fun u hu i =>
    ((hloc u hu).1.continuousAlternatingMap_apply (fun _ => differentiableAt_const _)).const_mul _
  have Hd : ∀ x ∈ (Set.pi univ fun i => Ioo ((0 : Fin (n + 1) → ℝ) i) ((1 : Fin (n + 1) → ℝ) i)) \
      (∅ : Set (Fin (n + 1) → ℝ)), ∀ i, HasFDerivAt (f i) (fderiv ℝ (f i) x) x := by
    intro x hx i
    exact (hfd x (by simpa using hx.1) i).hasFDerivAt
  have hdivEq : ∀ u ∈ OCube (n + 1), ∑ i, fderiv ℝ (f i) u (Pi.single i 1) = Tint ψ a c u := by
    intro u hu
    rw [← (hloc u hu).2, extDeriv_apply (hloc u hu).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    rw [fderiv_const_mul ((hloc u hu).1.continuousAlternatingMap_apply
      (fun _ => differentiableAt_const _))]
    simp [he]
  have hmeasO : MeasurableSet (OCube (n + 1)) := (isOpen_oCube _).measurableSet
  have Hi : IntegrableOn (fun x => ∑ i, fderiv ℝ (f i) x (Pi.single i 1)) (Icc 0 1) := by
    have h1 : IntegrableOn (TintW ψ a c) (OCube (n + 1)) :=
      ((continuousOn_tintW hψ ha c).integrableOn_compact (isCompact_cube _)).mono_set
        (oCube_subset _)
    have h2 : IntegrableOn (fun x => ∑ i, fderiv ℝ (f i) x (Pi.single i 1)) (OCube (n + 1)) :=
      h1.congr_fun (fun u hu => by rw [hdivEq u hu, tintW_eq a c hu]) hmeasO
    exact h2.congr_set_ae (oCube_ae_eq _).symm
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (0 : Fin (n + 1) → ℝ) 1
    zero_le_one f (fun i u => fderiv ℝ (f i) u) ∅ countable_empty Hc Hd Hi
  have hL : ∫ u in Cube (n + 1), Tint ψ a c u =
      ∫ u in Icc 0 1, ∑ i, fderiv ℝ (f i) u (Pi.single i 1) := by
    rw [← setIntegral_congr_set (oCube_ae_eq _), ← setIntegral_congr_set (oCube_ae_eq _)]
    exact setIntegral_congr_fun hmeasO fun u hu => (hdivEq u hu).symm
  rw [hL, hdiv]
  simp only [bdry]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hface : ∀ ε : ℝ, ∀ y, f i (Fin.insertNth i ε y) = (-1 : ℂ) ^ (i : ℕ) * FintW ψ a c i ε y := by
    intro ε y
    simp only [hf, hνapp, FintW, face, he]
    rw [mul_comm (a _)]
    rfl
  have h0 : ((0 : Fin (n + 1) → ℝ) ∘ i.succAbove) = 0 := rfl
  have h1 : ((1 : Fin (n + 1) → ℝ) ∘ i.succAbove) = 1 := rfl
  simp only [h0, h1, Pi.zero_apply, Pi.one_apply, hface, integral_const_mul, mul_sub]

end Problem26.S4
