module

public import Problem26.S4.Mass

/-!
# S4: linearity of the Stokes defect `Bdef` in the coefficient, and its order-0 bound
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace Problem26.S4

variable {n N : ℕ}

/-- `Φ` and all its facets are tame. -/
def FaceTame (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) : Prop :=
  Tame Φ ∧ ∀ i : Fin (n + 1), ∀ ε ∈ ({0, 1} : Set ℝ), Tame (Φ ∘ face i ε)

variable {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)}

lemma integrableOn_fint {i : Fin (n + 1)} {ε : ℝ} (hT : Tame (Φ ∘ face i ε))
    {a : (Fin N → ℝ) → ℂ} (ha : Continuous a) (c : Fin n → Fin N) :
    IntegrableOn (Fint Φ a c i ε) (Cube n) :=
  IntegrableOn.continuousOn_mul (ha.comp_continuousOn hT.1) (hT.2.some.integrableOn_J c).ofReal
    (isCompact_cube n)

lemma tint_sum {ι : Type*} (s : Finset ι) {a : ι → (Fin N → ℝ) → ℂ}
    (ha : ∀ k ∈ s, ContDiff ℝ 1 (a k)) (c : Fin n → Fin N) (u : Fin (n + 1) → ℝ) :
    Tint Φ (fun x => ∑ k ∈ s, a k x) c u = ∑ k ∈ s, Tint Φ (a k) c u := by
  simp only [Tint]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_fun_sum fun k hk => ((ha k hk).differentiable (by norm_num)) _,
    ContinuousLinearMap.sum_apply, Finset.sum_mul]

lemma tint_const_mul (r : ℂ) {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ 1 a) (c : Fin n → Fin N)
    (u : Fin (n + 1) → ℝ) : Tint Φ (fun x => r * a x) c u = r * Tint Φ a c u := by
  simp only [Tint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_const_mul ((ha.differentiable (by norm_num)) _)]
  simp [mul_assoc]

lemma bdry_sum {ι : Type*} (s : Finset ι) {F : ι → Fin (n + 1) → ℝ → (Fin n → ℝ) → ℂ}
    (hF : ∀ k ∈ s, ∀ i, ∀ ε ∈ ({0, 1} : Set ℝ), IntegrableOn (F k i ε) (Cube n)) :
    bdry (fun i ε y => ∑ k ∈ s, F k i ε y) = ∑ k ∈ s, bdry (F k) := by
  simp only [bdry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k hk => hF k hk i 1 (by simp),
    integral_finsetSum _ fun k hk => hF k hk i 0 (by simp), ← Finset.sum_sub_distrib,
    Finset.mul_sum]

lemma bdry_const_mul (r : ℂ) (F : Fin (n + 1) → ℝ → (Fin n → ℝ) → ℂ) :
    bdry (fun i ε y => r * F i ε y) = r * bdry F := by
  simp only [bdry, integral_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma bdef_sum (hT : FaceTame Φ) {ι : Type*} (s : Finset ι) {a : ι → (Fin N → ℝ) → ℂ}
    (ha : ∀ k ∈ s, ContDiff ℝ 1 (a k)) (c : Fin n → Fin N) :
    Bdef Φ (fun x => ∑ k ∈ s, a k x) c = ∑ k ∈ s, Bdef Φ (a k) c := by
  simp only [Bdef]
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp only [tint_sum s ha]
    exact integral_finsetSum _ fun k hk =>
      hT.1.2.some.integrableOn_tint hT.1.1 (ha k hk) c
  · have : Fint Φ (fun x => ∑ k ∈ s, a k x) c = fun i ε y => ∑ k ∈ s, Fint Φ (a k) c i ε y := by
      funext i ε y; simp [Fint, Finset.sum_mul]
    rw [this, bdry_sum s fun k hk i ε hε => integrableOn_fint (hT.2 i ε hε) (ha k hk).continuous c]

lemma bdef_add (hT : FaceTame Φ) {a b : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (c : Fin n → Fin N) :
    Bdef Φ (fun x => a x + b x) c = Bdef Φ a c + Bdef Φ b c := by
  have := bdef_sum hT (Finset.univ : Finset (Fin 2)) (a := ![a, b])
    (fun k _ => by fin_cases k <;> simpa) c
  simpa [Fin.sum_univ_two] using this

lemma bdef_const_mul (r : ℂ) {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ 1 a) (c : Fin n → Fin N) :
    Bdef Φ (fun x => r * a x) c = r * Bdef Φ a c := by
  simp only [Bdef, tint_const_mul r ha, integral_const_mul, mul_sub]
  congr 1
  rw [← bdry_const_mul]
  congr 1
  funext i ε y
  simp [Fint, mul_assoc]

lemma bdef_zero (c : Fin n → Fin N) : Bdef Φ (fun _ => (0 : ℂ)) c = 0 := by
  simp [Bdef, Tint, Fint, bdry]

/-- **Order-0 bound** for the Stokes defect. -/
theorem FaceTame.bdef_bound (hT : FaceTame Φ) (c : Fin n → Fin N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : (Fin N → ℝ) → ℂ, ContDiff ℝ 1 a → ∀ A : ℝ,
      (∀ x ∈ Φ '' Cube (n + 1), ‖a x‖ ≤ A) → ‖Bdef Φ a c‖ ≤ M * A := by
  obtain ⟨MT, hMT0, hMT⟩ := hT.1.2.some.bound hT.1.1 c
  set Mf : Fin (n + 1) → ℝ → ℝ := fun i ε => ∫ y in Cube n, ‖J (Φ ∘ face i ε) c y‖
  have hMf0 : ∀ i ε, 0 ≤ Mf i ε := fun i ε => setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
  refine ⟨MT + ∑ i, (Mf i 1 + Mf i 0), add_nonneg hMT0 (Finset.sum_nonneg fun i _ =>
    add_nonneg (hMf0 i 1) (hMf0 i 0)), fun a ha A hA => ?_⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hface : ∀ i, ∀ ε ∈ ({0, 1} : Set ℝ), ‖∫ y in Cube n, Fint Φ a c i ε y‖ ≤ A * Mf i ε := by
    intro i ε hε
    have hε' : ε ∈ Icc (0 : ℝ) 1 := by rcases hε with rfl | rfl <;> simp
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hT.2 i ε hε).2.some.integrableOn_J c).norm.const_mul A) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun y hy => ?_
    rw [Fint, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hA _ ⟨_, face_mem_cube hε' hy, rfl⟩) (norm_nonneg _)
  have hb : ‖bdry (Fint Φ a c)‖ ≤ A * ∑ i, (Mf i 1 + Mf i 0) := by
    simp only [bdry, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (hface i 1 (by simp)) (hface i 0 (by simp)))
  calc ‖Bdef Φ a c‖ ≤ ‖∫ u in Cube (n + 1), Tint Φ a c u‖ + ‖bdry (Fint Φ a c)‖ := norm_sub_le _ _
    _ ≤ MT * A + A * ∑ i, (Mf i 1 + Mf i 0) := add_le_add (hMT a ha A hA) hb
    _ = (MT + ∑ i, (Mf i 1 + Mf i 0)) * A := by ring

end Problem26.S4
