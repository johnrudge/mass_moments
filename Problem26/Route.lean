module

public import Problem26.Claims

/-!
# Level 2: `RouteClaims n → R_KZ n` (Mathlib only)

This is the last step in the proof of Proposition 6.6 of the paper (with a different weight):
multiply (E1) by `w` and let `w → 0⁺`. Here (E1) and (E2) are the two conditions in the definition
of `ThimbleMellin` (`Problem26.Claims`). By Lemma A, `w B(w) → 0`; `ρ^w → 1`; so `w Z(w) → −a/(επ)`,
which lies in `periodRing` by (E2). As `a ∈ ℚ̄^×` and `ε = ±1`, `π⁻¹ ∈ periodRing`, hence
`(2πi)⁻¹ ∈ periodRing`.
-/

open MeasureTheory Filter Topology

@[expose] public section

namespace Problem26.Route

theorem qbar_mem_periodRing {z : ℂ} (hz : z ∈ KZ.Qbar) : z ∈ KZ.periodRing := by
  have := KZ.periodRing.algebraMap_mem (⟨z, hz⟩ : KZ.Qbar)
  simpa using this

theorem exp_two_mul (θ : ℝ) :
    Complex.exp (2 * θ * Complex.I) = Complex.exp (θ * Complex.I) ^ 2 := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem sectorConst_mem_Qbar {θ₁ θ₂ : ℝ} (h₁ : Complex.exp (θ₁ * Complex.I) ∈ KZ.Qbar)
    (h₂ : Complex.exp (θ₂ * Complex.I) ∈ KZ.Qbar) : sectorConst θ₁ θ₂ ∈ KZ.Qbar := by
  unfold sectorConst
  rw [exp_two_mul, exp_two_mul]
  exact div_mem (sub_mem (pow_mem h₂ 2) (pow_mem h₁ 2)) KZ.two_I_mem_Qbar

theorem sectorConst_ne_zero {θ₁ θ₂ : ℝ} (h : 0 < θ₂ - θ₁) (h' : θ₂ - θ₁ < Real.pi) :
    sectorConst θ₁ θ₂ ≠ 0 := by
  unfold sectorConst
  refine div_ne_zero (sub_ne_zero.2 fun heq => ?_) (by simp)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
  have him := congrArg Complex.im hk
  simp at him
  have hk' : θ₂ - θ₁ = k * Real.pi := by linarith
  have hpi := Real.pi_pos
  have h0 : (0 : ℝ) < k := by
    by_contra hc; have hc := not_lt.1 hc; nlinarith
  have h1 : (k : ℝ) < 1 := by
    by_contra hc; have hc := not_lt.1 hc; nlinarith
  have : (0 : ℤ) < k := by exact_mod_cast h0
  have : k < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- **`RouteClaims n → R_KZ n`** (compare the paper, Proposition 6.6). -/
theorem R_KZ_of_route {n : ℕ} (h : RouteClaims n) : R_KZ n := by
  intro f hq hnc hmom
  obtain ⟨ρ, θ₁, θ₂, hρ, -, h12, -, h12', hz1, hz2, ε, Z, hε, hE1, hE2⟩ := h.2 f hq hnc hmom
  have hf0 : f ≠ 0 := by simpa using hnc 0
  obtain ⟨C, hC⟩ := h.1 f hf0 ρ θ₁ θ₂ hρ
  set a := sectorConst θ₁ θ₂ with ha
  set B := mellinB f ρ θ₁ θ₂ with hB
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have key : ∀ w ∈ Set.Ioc (0 : ℝ) 1,
      (w : ℂ) * Z w = ((w : ℂ) * B w - a * ((ρ ^ w : ℝ) : ℂ)) / (ε * Real.pi) := by
    intro w hw
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.1.ne'
    have e := hE1 w hw
    rw [eq_div_iff (mul_ne_zero hε0 hπ)]
    have : (w : ℂ) * (B w - a * ((ρ ^ w : ℝ) : ℂ) / (w : ℂ)) = (w : ℂ) * (ε * Real.pi * Z w) := by
      rw [e]
    rw [mul_sub, mul_div_cancel₀ _ hw0] at this
    rw [this]; ring
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Set.Ioc (0 : ℝ) 1 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) Set.Ioo_subset_Ioc_self
  have hwB : Tendsto (fun w : ℝ => (w : ℂ) * B w) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun w : ℝ => w * C) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun w : ℝ => w * C) (𝓝 0) (𝓝 (0 * C)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [hev] with w hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1]
    exact mul_le_mul_of_nonneg_left (hC w hw).2 hw.1.le
  have hrho : Tendsto (fun w : ℝ => ((ρ ^ w : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun w : ℝ => ρ ^ w) 0 := Real.continuousAt_const_rpow hρ.ne'
    have : Tendsto (fun w : ℝ => ((ρ ^ w : ℝ) : ℂ)) (𝓝 0) (𝓝 (((ρ ^ (0 : ℝ) : ℝ)) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hc.tendsto
    rw [Real.rpow_zero, Complex.ofReal_one] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hlim : Tendsto (fun w : ℝ => ((w : ℂ) * B w - a * ((ρ ^ w : ℝ) : ℂ)) / (ε * Real.pi))
      (𝓝[>] 0) (𝓝 ((0 - a * 1) / (ε * Real.pi))) :=
    (hwB.sub (hrho.const_mul a)).div_const _
  have hlimZ : Tendsto (fun w : ℝ => (w : ℂ) * Z w) (𝓝[>] 0)
      (𝓝 ((0 - a * 1) / (ε * Real.pi))) := by
    refine hlim.congr' ?_
    filter_upwards [hev] with w hw
    exact (key w hw).symm
  have hL := hE2 _ hlimZ
  have ha0 : a ≠ 0 := sectorConst_ne_zero (by linarith) h12'
  have haQ : a⁻¹ ∈ KZ.Qbar := inv_mem (sectorConst_mem_Qbar hz1 hz2)
  have hεmem : ε ∈ KZ.periodRing := by
    rcases hε with rfl | rfl
    · exact one_mem _
    · exact neg_mem (one_mem _)
  have h2I : (2 * Complex.I)⁻¹ ∈ KZ.Qbar := inv_mem KZ.two_I_mem_Qbar
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have heq : ((2 * Real.pi * Complex.I : ℂ))⁻¹
      = -(ε * ((0 - a * 1) / (ε * Real.pi))) * a⁻¹ * (2 * Complex.I)⁻¹ := by
    field_simp
    ring
  rw [heq]
  exact mul_mem (mul_mem (neg_mem (mul_mem hεmem hL)) (qbar_mem_periodRing haQ))
    (qbar_mem_periodRing h2I)

end Problem26.Route

end
