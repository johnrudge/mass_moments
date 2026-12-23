module

public import Problem26.S1.Face
public import Problem26.S1.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# S1, one chart

`F : ℂ^n → ℂ` holomorphic with partial derivatives `G j`, weights `mw ζ = min(|ζ|, |1-ζ|)`,
`Dfun G z = (Σ_j mw(z_j)² |G_j z|²)^{1/2}`. Bounded forms: `bnd w = w/√(1+|w|²)`,
`tame x = x/(1+x)`.

`chart_line` (log-derivative bound + chain rule; paper, Lemma 8.5): if `φ : box → ℂ^n` has `Ready`
components `Re φ_j`, `Re φ_j - 1`, `Im φ_j`, then along coordinate lines of the box, on `{u_i ≥ ε}`,
`|∂_i bnd(F ∘ φ)| ≤ C_ε · Dfun G ∘ φ`.

`chart_finite` (**one-chart lemma**): if moreover `tame (Dfun G ∘ φ)`, `Re bnd(F ∘ φ)`,
`Im bnd(F ∘ φ)` are `Ready`, the limits `c` of `F(φ(w_k))` along sequences in the box with
`Dfun G (φ(w_k)) → 0` lie in a finite set (at most `2^N` values).
-/

@[expose] public section
noncomputable section

namespace Problem26.S1

open OAI.NumberTheory.Transcendence Rect Set Filter Topology

/-- The weight `min(|ζ|, |1-ζ|)`. -/
def mw (ζ : ℂ) : ℝ := min ‖ζ‖ ‖1 - ζ‖

variable {n N : ℕ}

/-- `D(z) = (Σ_j mw(z_j)² |G_j(z)|²)^{1/2}`. -/
def Dfun (G : Fin n → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℝ :=
  √(∑ j, (mw (z j) * ‖G j z‖) ^ 2)

/-- The bounded form `w/√(1+|w|²)` (a homeomorphism of `ℂ` onto the open unit disc). -/
def bnd (w : ℂ) : ℂ := w / ((√(1 + ‖w‖ ^ 2) : ℝ) : ℂ)

/-- The bounded form `x/(1+x)`. -/
def tame (x : ℝ) : ℝ := x / (1 + x)

lemma Dfun_nonneg (G : Fin n → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : 0 ≤ Dfun G z :=
  Real.sqrt_nonneg _

lemma mw_mul_le_Dfun (G : Fin n → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (j : Fin n) :
    mw (z j) * ‖G j z‖ ≤ Dfun G z := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun j => (mw (z j) * ‖G j z‖) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma sqrt_one_add_pos (w : ℂ) : 0 < √(1 + ‖w‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)

lemma norm_bnd (w : ℂ) : ‖bnd w‖ = ‖w‖ / √(1 + ‖w‖ ^ 2) := by
  rw [bnd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sqrt_one_add_pos w)]

lemma norm_bnd_le (w : ℂ) : ‖bnd w‖ ≤ 1 := by
  rw [norm_bnd, div_le_one (sqrt_one_add_pos w)]
  refine Real.le_sqrt_of_sq_le ?_
  linarith

lemma bnd_injective : Function.Injective bnd := by
  intro w w' h
  have hn : ‖w‖ = ‖w'‖ := by
    have h1 := congrArg (fun x => ‖x‖ ^ 2) h
    simp only [norm_bnd, div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + ‖w‖ ^ 2),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + ‖w'‖ ^ 2)] at h1
    have h2 : ‖w‖ ^ 2 = ‖w'‖ ^ 2 := by
      field_simp at h1
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have : ((√(1 + ‖w‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_one_add_pos w).ne'
  unfold bnd at h
  rw [hn] at h this
  exact (div_left_inj' this).mp h

lemma continuous_bnd : Continuous bnd := by
  unfold bnd
  refine continuous_id.div ?_ fun w => by exact_mod_cast (sqrt_one_add_pos w).ne'
  fun_prop

lemma tame_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tame x := div_nonneg hx (by linarith)

lemma tame_lt_one {x : ℝ} (hx : 0 ≤ x) : tame x < 1 := by
  rw [tame, div_lt_one (by linarith)]; linarith

lemma tame_div {x : ℝ} (hx : 0 ≤ x) : tame x / (1 - tame x) = x := by
  have h1 : (1:ℝ) + x ≠ 0 := by linarith
  unfold tame
  field_simp
  ring

lemma continuous_tame_at_zero : ContinuousAt tame 0 := by
  unfold tame
  exact continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)

/-- Derivative of the bounded form along a curve. -/
lemma bnd_hasDerivAt {γ : ℝ → ℂ} {γ' : ℂ} {s : ℝ} (hγ : HasDerivAt γ γ' s) :
    ∃ d, HasDerivAt (fun t => bnd (γ t)) d s ∧ ‖d‖ ≤ 2 * ‖γ'‖ := by
  set ρ : ℝ → ℝ := fun t => 1 + ‖γ t‖ ^ 2 with hρdef
  have hρ : HasDerivAt ρ (2 * inner ℝ (γ s) γ') s := hγ.norm_sq.const_add 1
  have hρpos : 0 < ρ s := by positivity
  set S := √(ρ s) with hSdef
  have hSpos : 0 < S := Real.sqrt_pos.mpr hρpos
  have hS : HasDerivAt (fun t => √(ρ t)) ((2 * inner ℝ (γ s) γ') / (2 * S)) s :=
    hρ.sqrt hρpos.ne'
  have hSinv := (hS.inv hSpos.ne').ofReal_comp
  have hprod := hγ.mul hSinv
  refine ⟨_, hprod.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_), ?_⟩
  · simp [bnd, ρ, div_eq_mul_inv]
  change ‖γ' * (((√(ρ s))⁻¹ : ℝ) : ℂ) + γ s * ((-(2 * inner ℝ (γ s) γ' / (2 * S)) / S ^ 2 : ℝ) : ℂ)‖
    ≤ 2 * ‖γ'‖
  rw [← hSdef]
  have hI : |inner ℝ (γ s) γ'| ≤ ‖γ s‖ * ‖γ'‖ := abs_real_inner_le_norm _ _
  have hS2 : S ^ 2 = 1 + ‖γ s‖ ^ 2 := Real.sq_sqrt hρpos.le
  have hS1 : 1 ≤ S := by nlinarith [sq_nonneg ‖γ s‖]
  have ha0 : 0 ≤ ‖γ s‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖γ'‖ := norm_nonneg _
  have hX : -(2 * inner ℝ (γ s) γ' / (2 * S)) / S ^ 2 = -(inner ℝ (γ s) γ' / S ^ 3) := by
    field_simp
  rw [hX]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_inv, abs_of_pos hSpos, abs_neg, abs_div, abs_of_pos (pow_pos hSpos 3)]
  have h1 : ‖γ'‖ * S⁻¹ ≤ ‖γ'‖ := by
    calc ‖γ'‖ * S⁻¹ ≤ ‖γ'‖ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hS1
      _ = ‖γ'‖ := mul_one _
  have h2 : ‖γ s‖ * (|inner ℝ (γ s) γ'| / S ^ 3) ≤ ‖γ'‖ := by
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hSpos 3)]
    have : ‖γ s‖ * |inner ℝ (γ s) γ'| ≤ ‖γ s‖ * (‖γ s‖ * ‖γ'‖) :=
      mul_le_mul_of_nonneg_left hI ha0
    have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hb0]
  linarith

/-- Hypotheses on the coordinates of a chart. -/
structure CoordReady (φ : BoxSpace N → Fin n → ℂ) : Prop where
  re (j : Fin n) : Ready (fun w => (φ w j).re)
  re1 (j : Fin n) : Ready (fun w => (φ w j).re - 1)
  im (j : Fin n) : Ready (fun w => (φ w j).im)

/-- Line derivative of a chart coordinate is bounded by the weight. -/
lemma coord_line {φ : BoxSpace N → Fin n → ℂ} (hφ : CoordReady φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ w ∈ (box : Set (BoxSpace N)), ∀ i, ε ≤ w i → ∀ j,
      ∃ v : ℂ, HasDerivAt (fun s => φ (Function.update w i s) j) v (w i) ∧
        ‖v‖ ≤ C * mw (φ w j) := by
  choose C1 hC1 h1 using fun j => ready_logderiv (hφ.re j) hε
  choose C2 hC2 h2 using fun j => ready_logderiv (hφ.re1 j) hε
  choose C3 hC3 h3 using fun j => ready_logderiv (hφ.im j) hε
  set C0 := ∑ j, (C1 j + C2 j + C3 j)
  have hle : ∀ j, C1 j ≤ C0 ∧ C2 j ≤ C0 ∧ C3 j ≤ C0 := by
    intro j
    have hj : C1 j + C2 j + C3 j ≤ C0 :=
      Finset.single_le_sum (f := fun j => C1 j + C2 j + C3 j)
        (fun k _ => by have := hC1 k; have := hC2 k; have := hC3 k; positivity)
        (Finset.mem_univ j)
    have := hC1 j; have := hC2 j; have := hC3 j
    exact ⟨by linarith, by linarith, by linarith⟩
  have hC00 : 0 ≤ C0 := Finset.sum_nonneg fun k _ => by
    have := hC1 k; have := hC2 k; have := hC3 k; positivity
  refine ⟨2 * C0, by positivity, fun w hw i hwi j => ?_⟩
  obtain ⟨α, hα, hαb⟩ := h1 j w hw i hwi
  obtain ⟨α', hα', hα'b⟩ := h2 j w hw i hwi
  obtain ⟨β, hβ, hβb⟩ := h3 j w hw i hwi
  have hαα' : α' = α := hα'.unique (hα.sub_const 1)
  rw [hαα'] at hα'b
  refine ⟨(α : ℂ) + (β : ℂ) * Complex.I, ?_, ?_⟩
  · have := hα.ofReal_comp.add (hβ.ofReal_comp.mul_const Complex.I)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [Complex.re_add_im]
  · have hn : ‖(α : ℂ) + (β : ℂ) * Complex.I‖ ≤ |α| + |β| := by
      refine (norm_add_le _ _).trans ?_
      simp [Complex.norm_real]
    set z := φ w j
    have hA : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hB : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hA1 : |z.re - 1| ≤ ‖1 - z‖ := by
      have := Complex.abs_re_le_norm (1 - z)
      simp only [Complex.sub_re, Complex.one_re] at this
      rwa [abs_sub_comm] at this
    have hB1 : |z.im| ≤ ‖1 - z‖ := by
      have := Complex.abs_im_le_norm (1 - z)
      simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this
      exact this
    obtain ⟨l1, l2, l3⟩ := hle j
    have e1 : |α| ≤ C0 * ‖z‖ :=
      hαb.trans (mul_le_mul l1 hA (abs_nonneg _) hC00)
    have e2 : |α| ≤ C0 * ‖1 - z‖ :=
      hα'b.trans (mul_le_mul l2 hA1 (abs_nonneg _) hC00)
    have e3 : |β| ≤ C0 * ‖z‖ := hβb.trans (mul_le_mul l3 hB (abs_nonneg _) hC00)
    have e4 : |β| ≤ C0 * ‖1 - z‖ := hβb.trans (mul_le_mul l3 hB1 (abs_nonneg _) hC00)
    refine hn.trans ?_
    unfold mw
    rcases le_total ‖z‖ ‖1 - z‖ with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

/-- Holomorphy of `F` with partial derivatives `G`. -/
def HasPartials (F : (Fin n → ℂ) → ℂ) (G : Fin n → (Fin n → ℂ) → ℂ) : Prop :=
  ∀ z, HasFDerivAt F (∑ j, G j z • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) z

/-- **Log-derivative bound + chain rule** in a chart. -/
theorem chart_line {F : (Fin n → ℂ) → ℂ} {G : Fin n → (Fin n → ℂ) → ℂ} (hF : HasPartials F G)
    {φ : BoxSpace N → Fin n → ℂ} (hφ : CoordReady φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ w ∈ (box : Set (BoxSpace N)), ∀ i, ε ≤ w i →
      ∃ d : ℂ, HasDerivAt (fun s => bnd (F (φ (Function.update w i s)))) d (w i) ∧
        ‖d‖ ≤ C * Dfun G (φ w) := by
  obtain ⟨C, hC0, hC⟩ := coord_line hφ hε
  refine ⟨2 * (C * n), by positivity, fun w hw i hwi => ?_⟩
  choose v hv hvb using hC w hw i hwi
  have hline : HasDerivAt (fun s => φ (Function.update w i s)) v (w i) := hasDerivAt_pi.mpr hv
  have hFz := (hF (φ (Function.update w i (w i)))).restrictScalars ℝ
  have hcomp := hFz.comp_hasDerivAt (w i) hline
  obtain ⟨d, hd, hdb⟩ := bnd_hasDerivAt hcomp
  refine ⟨d, hd, hdb.trans ?_⟩
  simp only [Function.update_eq_self, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have : ‖∑ j, G j (φ w) * v j‖ ≤ C * n * Dfun G (φ w) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖G j (φ w) * v j‖ ≤ ∑ _j : Fin n, C * Dfun G (φ w) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc ‖G j (φ w)‖ * ‖v j‖ ≤ ‖G j (φ w)‖ * (C * mw (φ w j)) :=
                mul_le_mul_of_nonneg_left (hvb j) (norm_nonneg _)
            _ = C * (mw (φ w j) * ‖G j (φ w)‖) := by ring
            _ ≤ C * Dfun G (φ w) := mul_le_mul_of_nonneg_left (mw_mul_le_Dfun G _ j) hC0
      _ = C * n * Dfun G (φ w) := by simp; ring
  linarith

end Problem26.S1
