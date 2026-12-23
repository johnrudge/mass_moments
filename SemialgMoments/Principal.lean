module

public import SemialgMoments.Mellin
public import SemialgMoments.Geometry
public import SemialgMoments.Defs
public import Problem26.ThmZ.Main
public import Problem26.ThmZ.RepMore

/-!
# Principal parts of rational germs (paper, Theorem 1.4)

If `Φ` agrees near `∞` with a function `r`, holomorphic off a finite set, with principal part
`Σ_j c_j s^{-j-1}` at `0`, then `c_0 - ν({0}) ∈ π𝒫` and `c_j ∈ π𝒫` for `j ≥ 1`.
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.LayerA Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## `π𝒫` -/

theorem piP_zero : piP 0 := ⟨0, zero_mem _, by simp⟩
theorem piP_add {a b : ℂ} (ha : piP a) (hb : piP b) : piP (a + b) := by
  obtain ⟨p, hp, rfl⟩ := ha; obtain ⟨q, hq, rfl⟩ := hb
  exact ⟨p + q, add_mem hp hq, by ring⟩
theorem piP_mul {a b : ℂ} (ha : a ∈ Problem26.KZ.periodRing) (hb : piP b) : piP (a * b) := by
  obtain ⟨q, hq, rfl⟩ := hb
  exact ⟨a * q, mul_mem ha hq, by ring⟩
theorem qbar_mem_periodRing {a : ℂ} (ha : a ∈ KZ.Qbar) : a ∈ Problem26.KZ.periodRing :=
  Problem26.KZ.periodRing.algebraMap_mem (⟨a, ha⟩ : KZ.Qbar)
theorem piP_neg {a : ℂ} (ha : piP a) : piP (-a) := by
  obtain ⟨p, hp, rfl⟩ := ha; exact ⟨-p, neg_mem hp, by ring⟩
theorem piP_sub {a b : ℂ} (ha : piP a) (hb : piP b) : piP (a - b) := by
  rw [sub_eq_add_neg]; exact piP_add ha (piP_neg hb)

/-! ## Angles -/

theorem arg_polar {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (t * Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_real_mul _ ht, Complex.exp_mul_I]
  exact_mod_cast Complex.arg_cos_add_sin_mul_I hθ


theorem exp_mul_ang_mem (m k : ℕ) : Complex.exp ((m * ang k : ℝ) * Complex.I) ∈ KZ.Qbar := by
  have : Complex.exp ((m * ang k : ℝ) * Complex.I) = Complex.exp (ang k * Complex.I) ^ m := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [this]; exact pow_mem (exp_ang_mem k) m

theorem ang_add (k i : ℕ) : ang (k + i) = ang k / 2 ^ i := by
  unfold ang; rw [pow_add, div_div]

/-- A cone `(ang (2k+1), ang (2k))` missing a finite set. -/
theorem exists_cone_missing {B : Set ℂ} (hB : B.Finite) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ s ∈ closedCone (ang (2 * k + 1)) (ang (2 * k)), s ∉ B := by
  by_contra hcon
  push Not at hcon
  choose! s hs hsB using hcon
  have hanti : ∀ i j : ℕ, i < j → ang (2 * j) < ang (2 * i + 1) := by
    intro i j hij
    unfold ang
    have : (2 : ℝ) ^ (2 * i + 1) < 2 ^ (2 * j) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have := Real.pi_pos
    gcongr
  have hinj : Function.Injective fun i : ℕ => s (i + 1) := by
    have key : ∀ i j : ℕ, i < j → s (i + 1) ≠ s (j + 1) := by
      intro i j hij h
      have h1 := (hs (i + 1) (by omega)).2.1
      have h2 := (hs (j + 1) (by omega)).2.2
      have h3 := hanti (i + 1) (j + 1) (by omega)
      rw [h] at h1
      linarith
    intro i j h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (key i j h1)
    · exact h1
    · exact absurd h.symm (key j i h1)
  exact Set.infinite_range_of_injective hinj
    (hB.subset (by rintro _ ⟨i, rfl⟩; exact hsB (i + 1) (by omega)))

theorem reg_std (γ₁ γ₂ : ℝ) : reg 0 1 0 γ₁ γ₂ = openCone γ₁ γ₂ := by ext s; simp [reg, mob]
theorem cReg_std (γ₁ γ₂ : ℝ) : cReg 0 1 0 γ₁ γ₂ = closedCone γ₁ γ₂ := by ext s; simp [cReg, mob]

theorem angC_mem {γ₁ γ₂ : ℝ} (h₁ : Complex.exp (γ₁ * Complex.I) ∈ KZ.Qbar)
    (h₂ : Complex.exp (γ₂ * Complex.I) ∈ KZ.Qbar)
    (hd : ((γ₂ - γ₁ : ℝ) : ℂ) ∈ Problem26.KZ.periodRing) (j : ℕ) :
    angC γ₁ γ₂ j ∈ Problem26.KZ.periodRing := by
  by_cases hj : j = 2
  · subst hj
    have : angC γ₁ γ₂ 2 = ((γ₂ - γ₁ : ℝ) : ℂ) := by
      simp [angC]
    rw [this]; exact hd
  · have h0 : ((2 : ℂ) - j) ≠ 0 := by
      intro h
      apply hj
      have : (j : ℂ) = 2 := by linear_combination -h
      exact_mod_cast this
    have h1 := integral_exp_mul_complex (a := γ₁) (b := γ₂)
      (mul_ne_zero h0 Complex.I_ne_zero)
    have h2 : angC γ₁ γ₂ j = (Complex.exp (((2 : ℂ) - j) * Complex.I * γ₂) -
        Complex.exp (((2 : ℂ) - j) * Complex.I * γ₁)) / (((2 : ℂ) - j) * Complex.I) := by
      rw [← h1, angC]
      congr 1; ext θ; congr 1; ring
    have hexp : ∀ γ : ℝ, Complex.exp (γ * Complex.I) ∈ KZ.Qbar →
        Complex.exp (((2 : ℂ) - j) * Complex.I * γ) ∈ KZ.Qbar := by
      intro γ hγ
      have : Complex.exp (((2 : ℂ) - j) * Complex.I * γ) =
          Complex.exp (γ * Complex.I) ^ 2 * (Complex.exp (γ * Complex.I) ^ j)⁻¹ := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [this]
      exact mul_mem (pow_mem hγ 2) (inv_mem (pow_mem hγ j))
    have hI : Complex.I ∈ KZ.Qbar := mem_algebraicClosure_iff.mpr
      (.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))
    rw [h2]
    refine qbar_mem_periodRing (div_mem (sub_mem (hexp _ h₂) (hexp _ h₁)) (mul_mem ?_ hI))
    exact sub_mem (by simpa using natCast_mem KZ.Qbar 2) (natCast_mem KZ.Qbar j)

/-! ## Period representations -/

open ThmZ in
theorem periodRep_one {w₀ : ℝ} : PeriodRep w₀ (fun _ => 1) :=
  ⟨1, fun _ => 1, one_ne_zero, analyticOnNhd_const, fun K =>
    ⟨Polynomial.C 1, PeriodPoly.C (one_mem _), by simpa using Asymptotics.isBigO_zero _ _⟩,
    fun w _ => by simp⟩

open ThmZ in
theorem periodRep_div {w₀ : ℝ} {c : ℂ} (hc : c ∈ Problem26.KZ.periodRing) {j : ℕ}
    (hj : (j : ℝ) < w₀) : PeriodRep w₀ (fun w => c / ((w : ℂ) - j)) := by
  rw [P26ThmZBridge.periodRing_eq] at hc
  have h := (periodRep_one (w₀ := w₀)).const_mul hc |>.div_ratpoly
    (Polynomial.X - Polynomial.C (j : ℚ)) (fun w hw => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, map_natCast]
      intro h0
      have : (w : ℂ) = j := sub_eq_zero.1 h0
      have : w = j := by exact_mod_cast this
      linarith)
  refine h.congr fun w _ => ?_
  simp

theorem zRep (N : ℕ) : ThmZ.ZRep N :=
  ThmZ.zRep_of_oneChartGen (ThmZ.oneChartGen_of_monoUnit (ThmZ.monoUnit N))

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-- The analytic core of Theorem 1.4: the residue, when the higher coefficients are in `π𝒫`. -/
theorem principal_core (hn : Nice f g R) {r : ℂ → ℂ} {Z : Set ℂ} (hZ : Z.Finite)
    (hr : ∀ s ∉ Z, DifferentiableAt ℂ r s) {R₂ : ℝ}
    (hfar : ∀ s, R₂ < ‖s‖ → Phi volume f g s = r s) {n : ℕ} (hn1 : 1 ≤ n) {c : ℕ → ℂ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      ‖r s - ∑ j ∈ Finset.range n, c j * s⁻¹ ^ (j + 1)‖ ≤ C)
    (hc : ∀ j, 1 ≤ j → piP (c j)) : piP (c 0 - ∫ x in f ⁻¹' {0}, g x) := by
  obtain ⟨E, R', hRR, hE, hEQ, hR'0, hth⟩ := thimbleThm N f g R hn
  obtain ⟨k, hk, hmiss⟩ := exists_cone_missing (hE.union hZ)
  set γ₁ := ang (2 * k + 1) with hγ₁
  set γ₂ := ang (2 * k) with hγ₂
  set α₁ : ℝ := (5 : ℕ) * ang (2 * k + 3) with hα₁
  set α₂ : ℝ := (3 : ℕ) * ang (2 * k + 2) with hα₂
  have hθ := ang_pos (2 * k)
  have hθ4 := ang_le (k := 2 * k) (by omega)
  have hpi := Real.pi_pos
  have e1 : γ₁ = γ₂ / 2 := by rw [hγ₁, ang_add]; norm_num; rfl
  have e2 : α₁ = 5 / 8 * γ₂ := by rw [hα₁, ang_add]; push_cast; rw [hγ₂]; ring
  have e3 : α₂ = 3 / 4 * γ₂ := by rw [hα₂, ang_add]; push_cast; rw [hγ₂]; ring
  have hγ20 : 0 < γ₂ := hθ
  have hγ2π : γ₂ ≤ Real.pi / 4 := hθ4
  have hga : GoodAngles γ₁ γ₂ := ⟨by linarith, by linarith, by linarith, by linarith,
    exp_ang_mem _, exp_ang_mem _⟩
  have hαQ₁ : Complex.exp (α₁ * Complex.I) ∈ KZ.Qbar := exp_mul_ang_mem 5 _
  have hαQ₂ : Complex.exp (α₂ * Complex.I) ∈ KZ.Qbar := exp_mul_ang_mem 3 _
  obtain ⟨M, F, G, R₁, e, hF, hG, hloc, he, hefar, hid⟩ := thimble_data hn
    (by linarith : γ₂ ≤ Real.pi) (hth 0 1 0 (zero_mem KZ.Qbar) (one_mem KZ.Qbar) one_ne_zero
      (zero_mem KZ.Qbar) (by simp) γ₁ γ₂ hga (by
        rw [cReg_std]; exact fun s hs h => hmiss s hs (Or.inl h)))
  have hVo : IsOpen (openCone γ₁ γ₂) := by
    rw [← reg_std]; exact isOpen_reg 0 1 0 (by linarith)
  have hfarV : ∀ s ∈ openCone γ₁ γ₂, max R R₁ < ‖s‖ → s ∈ farPart 0 1 0 γ₁ γ₂ R R₁ := by
    intro s hs h1
    exact ⟨by rw [reg_std]; exact hs, (le_max_left _ _).trans_lt h1,
      Or.inl ((le_max_right _ _).trans_lt h1)⟩
  rw [reg_std] at hloc he hid
  set V := openCone γ₁ γ₂ with hV
  have hVc : V ⊆ closedCone γ₁ γ₂ := fun s hs => ⟨hs.1, hs.2.1.le, hs.2.2.le⟩
  -- `e = r` on `V`
  have her : EqOn e r V := by
    set T := max (max R R₁) R₂ + 1 with hT
    have hT0 : 0 < T := by
      have := hn.nonneg.trans ((le_max_left R R₁).trans (le_max_left _ R₂)); linarith
    let z₀ : ℂ := T * Complex.exp (α₂ * Complex.I)
    have hz₀n : ‖z₀‖ = T := by
      simp only [z₀, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact Real.norm_of_nonneg hT0.le
    have hz₀V : z₀ ∈ V := by
      refine ⟨norm_pos_iff.1 (hz₀n ▸ hT0), ?_⟩
      simp only [z₀]
      rw [arg_polar hT0 ⟨by linarith, by linarith⟩]
      exact ⟨by linarith, by linarith⟩
    have hev : e =ᶠ[𝓝 z₀] r := by
      filter_upwards [hVo.mem_nhds hz₀V, (isOpen_lt (continuous_const
        (y := max (max R R₁) R₂)) continuous_norm).mem_nhds (by
          rw [mem_ofPred_eq, hz₀n]; linarith)] with s h1 h2
      rw [hefar (hfarV s h1 ((le_max_left _ _).trans_lt h2)), hfar s ((le_max_right _ _).trans_lt h2)]
    exact (he.analyticOnNhd hVo).eqOn_of_preconnected_of_eventuallyEq
      ((show DifferentiableOn ℂ r V from fun s hs =>
        (hr s fun h => hmiss s (hVc hs) (Or.inr h)).differentiableWithinAt).analyticOnNhd hVo)
      (isPreconnected_openCone (by linarith) (by linarith)) hz₀V hev
  -- the sector
  set S := sector 1 α₁ α₂ with hS
  have hSo : IsOpen S := isOpen_sector (by linarith)
  have hSm := hSo.measurableSet
  have hSV : S ⊆ V := fun s hs => ⟨ne_zero_of_mem_sector hs, by linarith [hs.2.2.1],
    by linarith [hs.2.2.2]⟩
  have hSsa : Geo.SA ∅ (fun s : ℂ => s ∈ S) :=
    sa_sector (by linarith) (by linarith) (by linarith) hαQ₁ hαQ₂
  let K : ℝ → Set ℂ := fun ρ =>
    (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Icc ρ 1 ×ˢ Icc α₁ α₂)
  have hK : ∀ ρ, IsCompact (K ρ) := fun ρ =>
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKV : ∀ ρ, 0 < ρ → K ρ ⊆ V := by
    rintro ρ hρ _ ⟨⟨t, θ⟩, ⟨⟨ht1, ht2⟩, hθ1, hθ2⟩, rfl⟩
    have ht0 : 0 < t := hρ.trans_le ht1
    refine ⟨mul_ne_zero (by exact_mod_cast ht0.ne') (Complex.exp_ne_zero _), ?_⟩
    have hθ1' : α₁ ≤ θ := hθ1
    have hθ2' : θ ≤ α₂ := hθ2
    simp only
    rw [arg_polar ht0 ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith⟩
  have hSK : ∀ ρ, ∀ s ∈ S, ρ ≤ ‖s‖ → s ∈ K ρ := by
    intro ρ s hs h1
    exact ⟨(‖s‖, Complex.arg s), ⟨⟨h1, hs.2.1.le⟩, hs.2.2.1.le, hs.2.2.2.le⟩,
      Complex.norm_mul_exp_arg_mul_I s⟩
  have hFm := measurable_of_sa hF
  have hGm := measurable_of_sa hG
  obtain ⟨w₀, hw₀, hw⟩ := tame_on hF hG (a := 0) (zero_mem KZ.Qbar) hSsa (ρ := 1)
    (fun s hs => by rw [sub_zero]; exact hs.2.1.le) (fun ρ hρ =>
      (hloc (K ρ) (hK ρ) (hKV ρ hρ)).mono_set (preimage_mono fun s hs =>
        hSK ρ s hs.1 (by have := hs.2; simpa using this)))
  -- the remainder
  let h : ℂ → ℂ := fun s => e s - ∑ j ∈ Finset.range n, c j * s⁻¹ ^ (j + 1)
  have hV0 : ∀ s ∈ V, s ≠ 0 := fun s hs => hs.1
  have hhc : ContinuousOn h V := by
    refine he.continuousOn.sub (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_)
    exact (continuousOn_inv₀.mono fun s hs => hV0 s hs).pow _
  obtain ⟨C', hC'⟩ := (hK (δ / 2)).exists_bound_of_continuousOn (hhc.mono (hKV _ (by positivity)))
  set C₀ := max 0 (max C C') with hC₀
  have hhb : ∀ s ∈ S, ‖h s‖ ≤ C₀ := by
    intro s hs
    rcases lt_or_ge ‖s‖ (δ / 2) with h1 | h1
    · have h2 : ‖h s‖ ≤ C := by
        simp only [h]; rw [her (hSV hs)]
        exact hC s (norm_pos_iff.2 (ne_zero_of_mem_sector hs)) (by linarith)
      exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC' s (hSK _ s hs h1)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hhm : AEStronglyMeasurable h (volume.restrict S) := (hhc.mono hSV).aestronglyMeasurable hSm
  have hhi : ∀ w : ℝ, 0 < w → IntegrableOn (fun s => kw w s * h s) S := fun w hw =>
    integrableOn_kw_bounded hw hhm hhb
  have hPi : ∀ w : ℝ, 0 < w → IntegrableOn (fun s => kw w s * Phi volume f g s) S := fun w hw =>
    integrableOn_kw_Phi hn.meas_f hn.int_g hw
  set W : ℝ := max w₀ (n + 1) with hW
  have hWw : w₀ ≤ W := le_max_left _ _
  have hWn : (n : ℝ) + 1 ≤ W := le_max_right _ _
  have hW0 : 0 < W := hw₀.trans_le hWw
  have hkwc : ∀ w, ContinuousOn (kw w) S := fun w s hs =>
    (continuousAt_kw (ne_zero_of_mem_sector hs)).continuousWithinAt
  have hGi : ∀ w, W ≤ w → IntegrableOn (fun u => kw w (F u) * G u) (F ⁻¹' S) := by
    intro w hWw'
    refine Integrable.mono' hw (((measurable_kw w).comp hFm).mul hGm).aestronglyMeasurable
      ((ae_restrict_iff' (hFm hSm)).2 (ae_of_all _ fun u hu => ?_))
    have hu' : F u ∈ S := hu
    have hu0 := ne_zero_of_mem_sector hu'
    rw [norm_mul, norm_kw hu0, sub_zero]
    gcongr ?_ * _
    exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hu0) hu'.2.1.le (by linarith)
  -- the moment integral as a `PeriodRep`
  classical
  let t : (Fin M → ℝ) → ℝ := fun u => if F u ∈ S then ‖F u‖ else 0
  let g' : (Fin M → ℝ) → ℂ := fun u =>
    if F u ∈ S then F u / (starRingEnd ℂ (F u)) ^ 2 * G u else 0
  have hSF : Geo.SA ∅ (fun u => F u ∈ S) := hSsa.comp hF
  have ht : Geo.SA ∅ t := by simp only [t]; sadef
  have hg' : Geo.SA ∅ g' := by simp only [g']; sadef
  have hI0 : ∀ w, 0 < w → ∫ u, ((t u ^ w : ℝ) : ℂ) * g' u = ∫ u in F ⁻¹' S, kw w (F u) * G u := by
    intro w hw'
    rw [← integral_indicator (hFm hSm)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [t, g', indicator, mem_preimage]
    split_ifs with hu
    · simp only [kw]; ring
    · simp
  have hrep := zRep M t g' 1 W ht hg' (fun u => by
      simp only [t]; split_ifs with hu
      · exact ⟨norm_nonneg _, hu.2.1.le⟩
      · simp) hW0 (by
      have h1 := Integrable.norm (hGi W le_rfl)
      rw [← IntegrableOn, ← integrable_indicator_iff (hFm hSm)] at h1
      refine h1.congr (ae_of_all _ fun u => ?_)
      simp only [t, g', indicator, mem_preimage]
      split_ifs with hu
      · rw [norm_mul, kw, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        ring
      · simp)
  -- coefficients
  have hcd : ∀ j, ∃ d ∈ Problem26.KZ.periodRing, 1 ≤ j → c j = (Real.pi : ℂ) * d := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨d, hd, hd'⟩ := hc j hj; exact ⟨d, hd, fun _ => hd'⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hj⟩
  choose d hdP hd using hcd
  have hαd : ((α₂ - α₁ : ℝ) : ℂ) ∈ Problem26.KZ.periodRing := by
    have : ((α₂ - α₁ : ℝ) : ℂ) = ((1 / 8 / 2 ^ (2 * k) : ℚ) : ℂ) * Real.pi := by
      rw [e2, e3, hγ₂, ang]; push_cast; ring
    rw [this]
    refine mul_mem (qbar_mem_periodRing ?_) Problem26.KZ.pi_mem_periodRing
    simpa using KZ.Qbar.algebraMap_mem (1 / 8 / 2 ^ (2 * k) : ℚ)
  have hang := angC_mem hαQ₁ hαQ₂ hαd
  have hrep2 : ThmZ.PeriodRep W (fun w => (∫ u, ((t u ^ w : ℝ) : ℂ) * g' u) -
      ∑ j ∈ Finset.Ico 1 n, d j * angC α₁ α₂ j / ((w : ℂ) - j)) := by
    refine hrep.sub (ThmZ.PeriodRep.sum _ fun j hj => periodRep_div (mul_mem (hdP j) (hang j)) ?_)
    have : (j : ℝ) < n := by exact_mod_cast (Finset.mem_Ico.1 hj).2
    linarith
  -- the analytic function
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let A : ℝ → ℂ := fun w => (Real.pi : ℂ)⁻¹ * (c 0 * angC α₁ α₂ 0 * (w : ℂ)⁻¹ +
    (∫ s in S, kw w s * h s) - ∫ s in S, kw w s * Phi volume f g s)
  have hA : AnalyticOnNhd ℝ A (Ioi 0) := by
    have a1 : AnalyticOnNhd ℝ (fun w : ℝ => c 0 * angC α₁ α₂ 0 * (w : ℂ)⁻¹) (Ioi 0) := by
      intro w hw
      exact analyticAt_const.mul ((analyticAt_ofReal w).inv (by
        have : (0 : ℝ) < w := hw
        exact_mod_cast this.ne'))
    exact analyticOnNhd_const.mul ((a1.add (analytic_mellin hhi)).sub (analytic_mellin hPi))
  have hAI : ∀ w, W ≤ w → A w = (∫ u, ((t u ^ w : ℝ) : ℂ) * g' u) -
      ∑ j ∈ Finset.Ico 1 n, d j * angC α₁ α₂ j / ((w : ℂ) - j) := by
    intro w hWw'
    have hw0 : 0 < w := hW0.trans_le hWw'
    have hjw : ∀ j ∈ Finset.range n, (j : ℝ) < w := by
      intro j hj
      have : (j : ℝ) < n := by exact_mod_cast Finset.mem_range.1 hj
      linarith
    have hei : ∀ s, kw w s * e s = (∑ j ∈ Finset.range n, c j * (kw w s * s⁻¹ ^ (j + 1))) +
        kw w s * h s := by
      intro s
      simp only [h, mul_sub, Finset.mul_sum]
      have : ∀ j ∈ Finset.range n, c j * (kw w s * s⁻¹ ^ (j + 1)) =
          kw w s * (c j * s⁻¹ ^ (j + 1)) := fun j _ => by ring
      rw [Finset.sum_congr rfl this]; ring
    have hsi : ∀ j ∈ Finset.range n,
        Integrable (fun s => c j * (kw w s * s⁻¹ ^ (j + 1))) (volume.restrict S) := fun j hj =>
      Integrable.const_mul (integrableOn_kw_pow (hjw j hj)) _
    have hei' : IntegrableOn (fun s => kw w s * e s) S := by
      simp_rw [hei]
      exact (integrable_finsetSum _ hsi).add (hhi w hw0)
    have h1 := weighted_identity' hSo isBounded_sector hFm
      (fun φ h1 h2 h3 => hid φ h1 h2 (h3.trans hSV)) (hkwc w) (hPi w hw0) (hGi w hWw') hei'
    simp_rw [hei] at h1
    rw [integral_add (integrable_finsetSum _ hsi) (hhi w hw0), integral_finsetSum _ hsi] at h1
    have h2 : ∑ j ∈ Finset.range n, ∫ s in S, c j * (kw w s * s⁻¹ ^ (j + 1)) =
        c 0 * angC α₁ α₂ 0 * (w : ℂ)⁻¹ +
          (Real.pi : ℂ) * ∑ j ∈ Finset.Ico 1 n, d j * angC α₁ α₂ j / ((w : ℂ) - j) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.mul_sum]
      congr 1
      · rw [integral_const_mul, integral_kw_pow (by linarith) (by linarith) (by linarith)
          (by simpa using hw0)]
        simp; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Ico.1 hj
        rw [integral_const_mul, integral_kw_pow (by linarith) (by linarith) (by linarith)
          (hjw j (Finset.mem_range.2 hj'.2)), hd j hj'.1]
        ring
    rw [h2] at h1
    rw [hI0 w hw0]
    simp only [A]
    rw [inv_mul_eq_iff_eq_mul₀ hπ]
    linear_combination -h1
  have hlim : Tendsto (fun w : ℝ => (w : ℂ) * A w) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ)⁻¹ * (c 0 * angC α₁ α₂ 0 + 0 -
        angC α₁ α₂ 0 * ∫ x in f ⁻¹' {0}, g x))) := by
    have l1 : Tendsto (fun w : ℝ => c 0 * angC α₁ α₂ 0 * ((w : ℂ) * (w : ℂ)⁻¹)) (𝓝[>] 0)
        (𝓝 (c 0 * angC α₁ α₂ 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have : (0 : ℝ) < w := hw
      rw [mul_inv_cancel₀ (by exact_mod_cast this.ne'), mul_one]
    have l2 := tendsto_mellin_bounded (γ₁ := α₁) (γ₂ := α₂) (h := h) (le_max_left _ _) hhb
    have l3 := tendsto_mellin_Phi (γ₁ := α₁) (γ₂ := α₂) hn.meas_f hn.int_g (by linarith)
      (by linarith) (by linarith)
    refine (((l1.add l2).sub l3).const_mul (Real.pi : ℂ)⁻¹).congr fun w => ?_
    simp only [A]; ring
  have hL := hrep2.mem_of_tendsto hW0 hA hAI hlim
  rw [← P26ThmZBridge.periodRing_eq] at hL
  have hs0 : angC α₁ α₂ 0 ≠ 0 := by
    rw [angC_zero]; exact Route.sectorConst_ne_zero (by linarith) (by linarith)
  have hsQ : (angC α₁ α₂ 0)⁻¹ ∈ Problem26.KZ.periodRing := by
    rw [angC_zero]; exact qbar_mem_periodRing (inv_mem (Route.sectorConst_mem_Qbar hαQ₁ hαQ₂))
  refine ⟨_, mul_mem hsQ hL, ?_⟩
  field_simp
  ring

/-! ## All coefficients -/

/-- `Φ` of `(f, f^j g)` is `s^j Φ - Σ_{i<j} M_i s^{j-1-i}`. -/
theorem Phi_pow_mul (hn : Nice f g R) (j : ℕ) {s : ℂ} (hs : R < ‖s‖) :
    Phi volume f (fun x => f x ^ j * g x) s =
      s ^ j * Phi volume f g s - ∑ i ∈ Finset.range j, mom f g i * s ^ (j - 1 - i) := by
  have h1 := integrable_kernel_far hn.meas_f hn.bd hn.int_g hs
  have h2 := fun m => integrable_pow_mul hn.meas_f hn.bd hn.int_g m
  simp only [Phi, mom]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => (h2 i).mul_const _), ← integral_const_mul,
    ← integral_sub (h1.const_mul _) (integrable_finsetSum _ fun i _ => (h2 i).mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hne : s - f x ≠ 0 := by
    have := sub_norm_pos hn.bd (s := s) x
    intro h; rw [h, norm_zero] at this; linarith
  have hgeo : (∑ i ∈ Finset.range j, f x ^ i * s ^ (j - 1 - i)) * (f x - s) = f x ^ j - s ^ j :=
    (Commute.all (f x) s).geom_sum₂_mul j
  have h3 : ∑ i ∈ Finset.range j, f x ^ i * g x * s ^ (j - 1 - i) =
      (∑ i ∈ Finset.range j, f x ^ i * s ^ (j - 1 - i)) * g x := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only
  rw [h3]
  field_simp
  linear_combination (-g x) * hgeo

theorem Nice.pow_mul (hn : Nice f g R) (j : ℕ) : Nice f (fun x => f x ^ j * g x) R where
  sa_f := hn.sa_f
  sa_g := by have h1 := hn.sa_f; have h2 := hn.sa_g; sadef
  bd := hn.bd
  int_g := integrable_pow_mul hn.meas_f hn.bd hn.int_g j

/-- **Principal parts at `0`.** -/
theorem principal_parts (hn : Nice f g R) {r : ℂ → ℂ} {Z : Set ℂ} (hZ : Z.Finite)
    (hr : ∀ s ∉ Z, DifferentiableAt ℂ r s) {R₂ : ℝ}
    (hfar : ∀ s, R₂ < ‖s‖ → Phi volume f g s = r s) {n : ℕ} {c : ℕ → ℂ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      ‖r s - ∑ j ∈ Finset.range n, c j * s⁻¹ ^ (j + 1)‖ ≤ C)
    (hc : ∀ j, n ≤ j → c j = 0) :
    piP (c 0 - ∫ x in f ⁻¹' {0}, g x) ∧ ∀ j, 1 ≤ j → piP (c j) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (δ / 2 : ℝ) (by simp [hδ.ne']) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith))
  -- one step
  have step : ∀ j, (∀ i, j + 1 ≤ i → piP (c i)) →
      piP (c j - ∫ x in f ⁻¹' {0}, f x ^ j * g x) := by
    intro j hj
    let P : ℂ → ℂ := fun s => ∑ i ∈ Finset.range j, mom f g i * s ^ (j - 1 - i)
    let Q : ℂ → ℂ := fun s => ∑ i ∈ Finset.range j, c i * s ^ (j - 1 - i)
    have hP : Differentiable ℂ P := by fun_prop
    have hQ : Differentiable ℂ Q := by fun_prop
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hQ.continuous.sub hP.continuous).continuousOn
    have := principal_core (hn.pow_mul j) (r := fun s => s ^ j * r s - P s) hZ
      (fun s hs => (((differentiableAt_id.pow j).mul (hr s hs))).sub (hP s))
      (R₂ := max R R₂) (fun s hs => by
        rw [Phi_pow_mul hn j ((le_max_left _ _).trans_lt hs), hfar s ((le_max_right _ _).trans_lt hs)])
      (n := n + 1) (by omega) (c := fun i => c (i + j)) (δ := min δ 1) (C := C + C₁)
      (by positivity) (fun s h0 h1 => ?_) (fun i hi => hj (i + j) (by omega))
    · simpa using this
    · have hs0 : s ≠ 0 := norm_pos_iff.1 h0
      have h2 := hC s h0 (h1.trans_le (min_le_left _ _))
      have h3 : ‖s‖ ≤ 1 := (h1.trans_le (min_le_right _ _)).le
      have h4 := hC₁ s (mem_closedBall_zero_iff.2 h3)
      have e1 : ∑ i ∈ Finset.range (j + (n + 1)), c i * s⁻¹ ^ (i + 1) =
          ∑ i ∈ Finset.range n, c i * s⁻¹ ^ (i + 1) := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm
        rw [hc i (by simpa using hi), zero_mul]
      have e2 : s ^ j * ∑ i ∈ Finset.range n, c i * s⁻¹ ^ (i + 1) =
          Q s + ∑ i ∈ Finset.range (n + 1), c (i + j) * s⁻¹ ^ (i + 1) := by
        rw [← e1, Finset.sum_range_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi := Finset.mem_range.1 hi
          have : s ^ j = s ^ (j - 1 - i) * s ^ (i + 1) := by rw [← pow_add]; congr 1; omega
          rw [this, inv_pow]; field_simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [add_comm j i, show i + j + 1 = (i + 1) + j by ring, pow_add s⁻¹ (i + 1) j]
          rw [inv_pow s j]; field_simp
      have e3 : s ^ j * r s - P s - ∑ i ∈ Finset.range (n + 1), c (i + j) * s⁻¹ ^ (i + 1) =
          s ^ j * (r s - ∑ i ∈ Finset.range n, c i * s⁻¹ ^ (i + 1)) + (Q s - P s) := by
        rw [mul_sub, e2]; ring
      rw [e3]
      refine (norm_add_le _ _).trans (add_le_add ?_ h4)
      rw [norm_mul, norm_pow]
      calc _ ≤ 1 * C := by gcongr; exact pow_le_one₀ (norm_nonneg _) h3
        _ = C := one_mul _
  have hall : ∀ m j, n ≤ j + m → 1 ≤ j → piP (c j) := by
    intro m
    induction m with
    | zero => intro j hj _; rw [hc j (by omega)]; exact piP_zero
    | succ m ih =>
      intro j hj hj1
      have h1 := step j fun i hi => ih i (by omega) (by omega)
      have h2 : ∫ x in f ⁻¹' {0}, f x ^ j * g x = 0 := by
        rw [setIntegral_congr_fun (g := fun _ => 0) (hn.meas_f (measurableSet_singleton 0))
          fun x hx => ?_]
        · simp
        · have : f x = 0 := hx
          simp [this, show j ≠ 0 by omega]
      rwa [h2, sub_zero] at h1
  have hall' : ∀ j, 1 ≤ j → piP (c j) := fun j hj => hall n j (by omega) hj
  refine ⟨?_, hall'⟩
  simpa using step 0 fun i hi => hall' i (by omega)

end SemialgMoments

end
