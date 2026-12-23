module

public import Problem26.SectorClaims
public import Problem26.CauchyTransform
public import Problem26.DbarUnique
public import Problem26.LayerA

/-!
# Layer C1: `ThimbleCurrent n → SectorRep n` (paper, Proposition 5.3)

C1 is the sector identity: the push-forward current `λ = F_*(g du)` represents
`−(Φ_real − 1/s) dA / π` on `V`.

* `phi_identity_of_current` (C1, general form): on a connected open `V ∌ 0`, a push-forward current
  `λ = F_*(g du)` with `∫ ∂̄X dλ = ∫_Q X(f(x)) dx` for `X ∈ C_c^∞(V)` which already represents
  `−(Φ_real − 1/s) dA / π` on a nonempty open `V' ⊆ V` represents it on all of `V`.
* `phi_identity_of_far` (C1 with the far field as matching region): `V' = V ∩ {|s| > R}`, for a
  radius `R ≥ sup_Q |f|`, using C1b.
* `sectorRep_of_thimbleCurrent`.

Ingredients: C1a/C1b in `Problem26.CauchyTransform`, C1c in `Problem26.DbarUnique`.
-/

open MeasureTheory MvPolynomial Filter Topology Set

@[expose] public section
noncomputable section

namespace Problem26.LayerC1

theorem integrable_dbar_mul_inv (X : ℂ → ℂ) (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hc : HasCompactSupport X) : Integrable (fun s => dbar X s * s⁻¹) := by
  have hdc : Continuous (dbar X) := continuous_dbar hX
  have hdk : HasCompactSupport (dbar X) := hasCompactSupport_dbar hc
  obtain ⟨R, hR⟩ := hdk.isCompact.isBounded.subset_ball 0
  have hinv : IntegrableOn (fun s : ℂ => s⁻¹) (Metric.ball 0 R) := by
    refine integrableOn_ball_of_norm_le_rpow (E := ℂ) (F := ℂ) (μ := volume) (C := 1) (α := 1)
      (by simp) (by simp) (Eventually.of_forall fun s => ?_) measurable_inv.aestronglyMeasurable
    rw [norm_inv, one_mul, Real.rpow_neg_one]
  obtain ⟨C, hC⟩ := hdc.bounded_above_of_compact_support hdk
  have h1 : IntegrableOn (fun s => dbar X s * s⁻¹) (Metric.ball 0 R) :=
    hinv.bdd_mul hdc.aestronglyMeasurable.restrict (Eventually.of_forall fun s => hC s)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro s hs
  exact hR (subset_tsupport _ (left_ne_zero_of_mul hs))

/-- **C1**, general form with matching region `V'`. -/
theorem phi_identity_of_current {n N : ℕ} (f : MvPolynomial (Fin n) ℂ)
    {V V' : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) (h0 : (0 : ℂ) ∉ V)
    (hV' : IsOpen V') (hV'V : V' ⊆ V) (hV'ne : V'.Nonempty)
    {F g : (Fin N → ℝ) → ℂ} (hF : Measurable F) (hg : Measurable g)
    (hloc : ∀ K, IsCompact K → K ⊆ V → IntegrableOn g (F ⁻¹' K))
    (hb : ∀ X : ℂ → ℂ, IsTestFn V X →
      ∫ u, dbar X (F u) * g u
        = ∫ x in Set.Icc (0 : Fin n → ℝ) 1, X (MvPolynomial.eval (fun i => (x i : ℂ)) f))
    (hmatch : ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V' →
      ∫ s, φ s * (PhiReal f s - s⁻¹) = -(Real.pi : ℂ) * ∫ u, φ (F u) * g u) :
    ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ s, φ s * (PhiReal f s - s⁻¹) = -(Real.pi : ℂ) * ∫ u, φ (F u) * g u := by
  have key := dbar_closed_eq_zero (μ := (volume : Measure ℂ)) (ν := (volume : Measure (Fin N → ℝ)))
    hV hVc hV' hV'V hV'ne (T₁ := id) (h₁ := fun s => PhiReal f s - s⁻¹) (T₂ := F)
    (h₂ := fun u => (Real.pi : ℂ) * g u) measurable_id
    ((phiReal_stronglyMeasurable f).aestronglyMeasurable.sub
      measurable_inv.aestronglyMeasurable) hF
    (aestronglyMeasurable_const.mul hg.aestronglyMeasurable)
    (fun K hK hKV => by
      refine (phiReal_integrableOn f hK).sub ?_
      refine ContinuousOn.integrableOn_compact hK ?_
      exact continuousOn_inv₀.mono fun s hs h => h0 (h ▸ hKV hs))
    (fun K hK hKV => (hloc K hK hKV).const_mul _)
    ?_ ?_
  · intro φ hφ hφc hφV
    have this : (∫ s, φ s * (PhiReal f s - s⁻¹)) + ∫ u, φ (F u) * ((Real.pi : ℂ) * g u) = 0 :=
      key φ hφ hφc hφV
    rw [show (∫ u, φ (F u) * ((Real.pi : ℂ) * g u)) = (Real.pi : ℂ) * ∫ u, φ (F u) * g u by
      rw [← integral_const_mul]; congr 1; ext u; ring] at this
    linear_combination this
  · intro X hX
    obtain ⟨hXs, hXc, hXV⟩ := hX
    show (∫ s, dbar X s * (PhiReal f s - s⁻¹)) + ∫ u, dbar X (F u) * ((Real.pi : ℂ) * g u) = 0
    have hX0 : X 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => h0 (hXV h))
    have e1 : ∫ s, dbar X s * (PhiReal f s - s⁻¹)
        = (∫ s, PhiReal f s * dbar X s) - ∫ s, dbar X s * s⁻¹ := by
      rw [← integral_sub (integrable_phiReal_mul_dbar f X hXs hXc)
        (integrable_dbar_mul_inv X hXs hXc)]
      congr 1; ext s; ring
    have e2 : ∫ s, dbar X s * s⁻¹ = -(Real.pi : ℂ) * X 0 := by
      have := integral_dbar_mul_inv_sub X hXs hXc 0
      simpa using this
    have e3 : ∫ u, dbar X (F u) * ((Real.pi : ℂ) * g u)
        = (Real.pi : ℂ) * ∫ u, dbar X (F u) * g u := by
      rw [← integral_const_mul]; congr 1; ext u; ring
    rw [e1, e2, e3, integral_phiReal_mul_dbar f X hXs hXc, hb X ⟨hXs, hXc, hXV⟩, hX0]
    ring
  · intro φ hφ hφc hφV
    show (∫ s, φ s * (PhiReal f s - s⁻¹)) + ∫ u, φ (F u) * ((Real.pi : ℂ) * g u) = 0
    rw [hmatch φ hφ hφc hφV, show (∫ u, φ (F u) * ((Real.pi : ℂ) * g u))
        = (Real.pi : ℂ) * ∫ u, φ (F u) * g u by
      rw [← integral_const_mul]; congr 1; ext u; ring]
    ring

/-- **C1** with the far field `{|s| > R}`, `R ≥ sup_Q |f|`, as matching region (paper,
Proposition 5.3). -/
theorem phi_identity_of_far {n N : ℕ} {f : MvPolynomial (Fin n) ℂ} (hmom : MomentsVanish f)
    {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) (h0 : (0 : ℂ) ∉ V) {R : ℝ}
    (hR : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, ‖MvPolynomial.eval (fun i => (x i : ℂ)) f‖ ≤ R)
    (hfar : ∃ s ∈ V, R < ‖s‖)
    {F g : (Fin N → ℝ) → ℂ} (hF : Measurable F) (hg : Measurable g)
    (hloc : ∀ K, IsCompact K → K ⊆ V → IntegrableOn g (F ⁻¹' K))
    (hb : ∀ X : ℂ → ℂ, IsTestFn V X →
      ∫ u, dbar X (F u) * g u
        = ∫ x in Set.Icc (0 : Fin n → ℝ) 1, X (MvPolynomial.eval (fun i => (x i : ℂ)) f))
    (hc : ∀ᵐ u, R < ‖F u‖ → g u = 0) :
    ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ s, φ s * (PhiReal f s - s⁻¹) = -(Real.pi : ℂ) * ∫ u, φ (F u) * g u := by
  set V' := V ∩ {s : ℂ | R < ‖s‖}
  have hV' : IsOpen V' := hV.inter (isOpen_lt continuous_const continuous_norm)
  obtain ⟨s₀, hs₀V, hs₀⟩ := hfar
  refine phi_identity_of_current f hV hVc h0 hV' inter_subset_left ⟨s₀, hs₀V, hs₀⟩ hF hg hloc hb ?_
  intro φ hφ hφc hφV
  have hL : ∀ s, φ s * (PhiReal f s - s⁻¹) = 0 := by
    intro s
    by_cases hs : s ∈ tsupport φ
    · rw [phiReal_eq_inv_of_far f hmom hR (hφV hs).2, sub_self, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
  have hRz : ∫ u, φ (F u) * g u = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [hc] with u hu
    by_cases hs : F u ∈ tsupport φ
    · simp [hu (hφV hs).2]
    · simp [image_eq_zero_of_notMem_tsupport hs]
  simp only [hL, integral_zero, hRz, mul_zero]

/-- **Layer C1** (paper, Proposition 5.3): `ThimbleCurrent n → SectorRep n`, with `ε = −1`. -/
theorem sectorRep_of_thimbleCurrent {n : ℕ} (h : ThimbleCurrent n) : SectorRep n := by
  intro f hq hnc hmom
  obtain ⟨ρ, θ₁, θ₂, hgood, V, R, hV, hVc, h0, hSV, hR, hfar, N, F, g, hF, hg, hloc, hb, hc,
    F₀, g₀, w₀, hw₀, hF₀SA, hg₀SA, hF₀m, hg₀m, hagree, hoff, hint⟩ := h f hq hnc
  refine ⟨ρ, θ₁, θ₂, hgood, N, F₀, g₀, -1, w₀, Or.inr rfl, hw₀, hF₀SA, hg₀SA, hF₀m, hg₀m,
    fun u hu => ?_, hint, fun φ hφ hφc hφS => ?_⟩
  · by_cases hFu : F u ∈ sector ρ θ₁ θ₂
    · rw [(hagree u hFu).1]; exact hFu
    · exact absurd (hoff u hFu) hu
  have hid := phi_identity_of_far hmom hV hVc h0 hR hfar hF hg hloc hb hc φ hφ hφc
    (hφS.trans hSV)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hs (hφS h)), zero_mul]), hid]
  have : ∫ u, φ (F u) * g u = ∫ u, φ (F₀ u) * g₀ u := by
    congr 1; ext u
    by_cases hFu : F u ∈ sector ρ θ₁ θ₂
    · rw [(hagree u hFu).1, (hagree u hFu).2]
    · rw [hoff u hFu, image_eq_zero_of_notMem_tsupport (fun h => hFu (hφS h)), zero_mul,
        mul_zero]
  rw [this]
  ring

end Problem26.LayerC1
