module

public import SemialgMoments.LimsupAlg
public import SemialgMoments.PolyGrowth
public import SemialgMoments.R.Pair
public import SemialgMoments.R.Assembly
public import SemialgMoments.R.EtS1
public import SemialgMoments.R.EtS2
public import SemialgMoments.R.EtS4
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# A uniform lower bound for the growth (paper, Theorem `thm:uniform`)

For `n`, `d` there is a `c > 0` with `limsup |∫_{[0,1]^n} f^m|^{1/m} ≥ c max |f|` for all `f` of degree
at most `d` (`theorem_uniform`). The main step is the lower semicontinuity of
`ρ(f) = limsup |∫ f^m|^{1/m}` (`lowerSemicontinuous_rho`).

The paper continues the germs `H_g(s) = Σ M_m(g) s^{-m-1}` along paths by means of a flow. Here the
push `R.etPush` for the trivial étale data `Y = ℂ^n` is used: near a point `s₀` outside the
exceptional set of `f` it gives one chain, on which `|s - g|` is bounded below for all `g` near `f` and
all `s` on a ray from (a neighbourhood of) `s₀` to infinity. By Stokes' theorem the integral over this
chain is `H_g`. The resulting bound on a circle `|s| = r'` bounds the moments, and this
passes to the limit; Montel's theorem is not needed.
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedVariables false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## The germ of a sequence -/

/-- The germ `Σ M_m s^{-m-1}`. -/
def germ (M : ℕ → ℂ) (s : ℂ) : ℂ := ∑' m : ℕ, M m * (s⁻¹) ^ (m + 1)

theorem differentiableOn_germ {M : ℕ → ℂ} {q C : ℝ} (hq : 0 < q) (hM : ∀ m, ‖M m‖ ≤ C * q ^ m) :
    DifferentiableOn ℂ (germ M) {s | q < ‖s‖} := by
  intro s₀ hs₀
  obtain ⟨r, hr1, hr2⟩ := exists_between (show q < ‖s₀‖ from hs₀)
  have hr : 0 < r := hq.trans hr1
  have hopen : IsOpen {s : ℂ | r < ‖s‖} := isOpen_lt continuous_const continuous_norm
  have hsum : Summable fun m : ℕ => C * r⁻¹ * (q * r⁻¹) ^ m :=
    (summable_geometric_of_lt_one (by positivity)
      (by rw [← div_eq_mul_inv]; exact (div_lt_one hr).2 hr1)).mul_left _
  have key : DifferentiableOn ℂ (germ M) {s : ℂ | r < ‖s‖} := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun m s hs => ?_) hopen
      (fun m s hs => ?_)
    · have : s ≠ 0 := norm_pos_iff.1 (hr.trans hs)
      exact ((differentiableAt_inv this).pow _).const_mul _ |>.differentiableWithinAt
    · rw [norm_mul, norm_pow, norm_inv]
      have hs' : ‖s‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr (le_of_lt hs)
      have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hM 0)
      calc _ ≤ (C * q ^ m) * (r⁻¹) ^ (m + 1) := by gcongr; exact hM m
        _ = _ := by rw [mul_pow]; ring
  exact (key.differentiableAt (hopen.mem_nhds hr2)).differentiableWithinAt

/-- Cauchy's estimate: a bound for the germ on a circle bounds the coefficients. -/
theorem coeff_le_of_germ_le {M : ℕ → ℂ} {q C r B : ℝ} (hq : 0 < q)
    (hM : ∀ m, ‖M m‖ ≤ C * q ^ m) (hqr : q < r) (hB : ∀ s : ℂ, ‖s‖ = r → ‖germ M s‖ ≤ B) (m : ℕ) :
    ‖M m‖ ≤ (r * B) * r ^ m := by
  have hr : 0 < r := hq.trans hqr
  set p := FormalMultilinearSeries.ofScalars ℂ M with hp
  set F : ℂ → ℂ := fun v => ∑' m : ℕ, M m * v ^ m with hF
  obtain ⟨Q, hQ⟩ : ∃ Q : NNReal, (Q : ℝ) = q⁻¹ := ⟨⟨q⁻¹, by positivity⟩, rfl⟩
  have hrad : (Q : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound C fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, hQ]
    calc _ ≤ C * q ^ n * (q⁻¹) ^ n := by gcongr; exact hM n
      _ = C := by rw [inv_pow]; field_simp
  have hsumF : p.sum = F := by
    funext v
    have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) M v
    simpa [FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using this
  have hpos : (0 : ENNReal) < Q := by
    rw [ENNReal.coe_pos, ← NNReal.coe_pos, hQ]; exact inv_pos.2 hq
  have hps := (p.hasFPowerSeriesOnBall (hpos.trans_le hrad)).mono hpos hrad
  rw [hsumF] at hps
  have hder : iteratedDeriv m F 0 = m.factorial * M m := by
    have h1 := hps.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hps.hasFPowerSeriesAt
    have h2 := congrArg (fun P => FormalMultilinearSeries.coeff P m) h1
    simp only [hp, FormalMultilinearSeries.coeff_ofScalars] at h2
    rw [← h2, mul_div_cancel₀ _ (by exact_mod_cast m.factorial_ne_zero)]
  have hd : DiffContOnCl ℂ F (ball 0 r⁻¹) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by positivity)]
    refine hps.analyticOnNhd.differentiableOn.mono fun v hv => ?_
    rw [Metric.eball_coe, mem_ball, hQ]
    exact (mem_closedBall.1 hv).trans_lt (inv_strictAnti₀ hq hqr)
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := r * B) m
    (inv_pos.2 hr) hd fun v hv => by
      have hv' : ‖v‖ = r⁻¹ := by simpa using hv
      have h1 := hB v⁻¹ (by rw [norm_inv, hv', inv_inv])
      have h2 : germ M v⁻¹ = v * F v := by
        rw [germ, hF, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [inv_inv, pow_succ]; ring
      rw [h2, norm_mul, hv', inv_mul_le_iff₀ hr] at h1
      exact h1
  rw [hder, norm_mul, Complex.norm_natCast, mul_div_assoc] at hb
  have := le_of_mul_le_mul_left hb (by positivity)
  rwa [inv_pow, div_inv_eq_mul] at this

/-! ## Moments of a polynomial over the cube -/

variable {n : ℕ}

/-- `∫_{[0,1]^n} f^m dx`. -/
def unifMom (f : MvPolynomial (Fin n) ℂ) (m : ℕ) : ℂ := ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m

/-- On `|s| > max |f|` the germ is the Cauchy transform. -/
theorem germ_unifMom (f : MvPolynomial (Fin n) ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x ∈ Icc (0 : Fin n → ℝ) 1, ‖evR f x‖ ≤ R) :
    (∀ m, ‖unifMom f m‖ ≤ 1 * R ^ m) ∧ ∀ s : ℂ, R < ‖s‖ →
      germ (unifMom f) s = ∫ x in Icc (0 : Fin n → ℝ) 1, (s - evR f x)⁻¹ := by
  set μ := (volume : Measure (Fin n → ℝ)).restrict (Icc 0 1)
  set f' := (Icc (0 : Fin n → ℝ) 1).indicator (evR f) with hf'
  have hm : Measurable f' := (continuous_evR f).measurable.indicator measurableSet_Icc
  have hb : ∀ x, ‖f' x‖ ≤ R := fun x => by
    by_cases hx : x ∈ Icc (0 : Fin n → ℝ) 1
    · rw [hf', indicator_of_mem hx]; exact hf x hx
    · rw [hf', indicator_of_notMem hx, norm_zero]; exact hR
  have hg : Integrable (fun _ : Fin n → ℝ => (1 : ℂ)) μ := integrable_const_iff.2 (Or.inr
    ⟨by rw [Measure.restrict_apply_univ, volume_cube]; exact ENNReal.one_lt_top⟩)
  have hmom : ∀ m, ∫ x, f' x ^ m * 1 ∂μ = unifMom f m := fun m => by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp only [hf', indicator_of_mem hx, mul_one]
  refine ⟨fun m => ?_, fun s hs => ?_⟩
  · have := norm_moment_le hm hb hg m
    rw [hmom] at this
    simpa [μ, Measure.real, volume_cube] using this
  · have := (hasSum_Phi hm hb hg hs).tsum_eq
    simp only [hmom] at this
    rw [germ, this, Phi]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp only [hf', indicator_of_mem hx, mul_one]

theorem exists_bound_cube (f : MvPolynomial (Fin n) ℂ) :
    ∃ R, 0 < R ∧ ∀ x ∈ Icc (0 : Fin n → ℝ) 1, ‖evR f x‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1)).exists_bound_of_continuousOn
    (continuous_evR f).continuousOn
  exact ⟨max R 1, lt_max_of_lt_right one_pos, fun x hx => (hR x hx).trans (le_max_left _ _)⟩

/-! ## The Cauchy transform of a pushed chain -/

theorem differentiableAt_transform {α : Type*} [MeasurableSpace α] {μ : Measure α} {h D : α → ℂ}
    (hh : AEStronglyMeasurable h μ) (hD : Integrable D μ) {s₀ : ℂ} {η : ℝ} (hη : 0 < η)
    (hs : ∀ᵐ x ∂μ, η ≤ ‖s₀ - h x‖) :
    DifferentiableAt ℂ (fun s => ∫ x, (s - h x)⁻¹ * D x ∂μ) s₀ := by
  set d := η / 2 with hd
  have hd0 : 0 < d := by positivity
  have hb : ∀ᵐ x ∂μ, ∀ s ∈ ball s₀ d, d ≤ ‖s - h x‖ := by
    filter_upwards [hs] with x hx s hs
    have h2 := norm_sub_norm_le (s₀ - h x) (s - h x)
    rw [sub_sub_sub_cancel_right] at h2
    rw [mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hm : ∀ s, AEStronglyMeasurable (fun x => (s - h x)⁻¹) μ := fun s =>
    (aemeasurable_const.sub hh.aemeasurable).inv.aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
      (F := fun s x => (s - h x)⁻¹ * D x)
      (F' := fun s x => -((s - h x) ^ 2)⁻¹ * D x) (x₀ := s₀)
      (bound := fun x => (d ^ 2)⁻¹ * ‖D x‖) (s := ball s₀ d) (ball_mem_nhds _ hd0)
      (Eventually.of_forall fun s => (hm s).mul hD.1)
      (hD.bdd_mul (c := η⁻¹) (hm s₀) ?_)
      ((((aemeasurable_const.sub hh.aemeasurable).pow_const 2).inv.neg.aestronglyMeasurable).mul hD.1)
      ?_ (hD.norm.const_mul _) ?_).2.differentiableAt
  · filter_upwards [hs] with x hx
    rw [norm_inv]; gcongr
  · filter_upwards [hb] with x hx s hs
    rw [norm_mul, norm_neg, norm_inv, norm_pow]
    gcongr
    exact hx s hs
  · filter_upwards [hb] with x hx s hs
    have hne : s - h x ≠ 0 := by
      have := hx s hs
      intro h; rw [h, norm_zero] at this; linarith
    have h1 : HasDerivAt (fun s => s - h x) 1 s := (hasDerivAt_id s).sub_const _
    refine ((h1.inv hne).mul_const (D x)).congr_deriv ?_
    simp [div_eq_mul_inv]

/-! ## The trivial étale data `Y = ℂ^n` -/

/-- `Y = ℂ^n`, `σ = id`. -/
def trivEt (n : ℕ) : R.EtData n n where
  c := id
  c_inj := Function.injective_id
  Y := univ
  O := univ
  σ := id
  closed_Y := isClosed_univ
  sa_Y := by simp only [mem_univ]; sadef
  open_O := isOpen_univ
  sa_O := by simp only [mem_univ]; sadef
  sa_σ := by unfold id; sadef
  Y_sub := subset_rfl
  σ_mem := fun _ _ => mem_univ _
  σ_id := fun _ _ => rfl
  σ_c := fun _ _ _ => rfl
  σ_diff := differentiable_id.differentiableOn
  σ_fib := fun x _ v hv => by
    have : v = 0 := funext hv
    rw [this, map_zero]

theorem ev_emb (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) : ev f (emb x) = evR f x := rfl

theorem sa_emb : Geo.SA Set.univ (emb (n := n)) := by
  unfold emb; sadef

theorem box_tail {u : Fin (n + 1) → ℝ} (hu : u ∈ box n 1) :
    u 0 ∈ Icc (0 : ℝ) 1 ∧ Fin.tail u ∈ cube n := by
  refine ⟨⟨by simpa using hu.1 0, by simpa using hu.2 0⟩, fun j => hu.1 j.succ, fun j => ?_⟩
  have := hu.2 j.succ
  rwa [Fin.cons_succ] at this

theorem cons_mem_box {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : Fin n → ℝ} (hx : x ∈ cube n) :
    (Fin.cons t x : Fin (n + 1) → ℝ) ∈ box n 1 := by
  constructor
  · intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ht.1
    · simpa using hx.1 j
  · intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ht.2
    · simpa using hx.2 j

/-! ## The push -/

/-- The level function of the cone of half-angle `ang k`, which is `{lev k > 0}`. -/
def lev (k : ℕ) (u : ℂ) : ℝ := u.re - Real.cos (ang k) * ‖u‖

theorem lev_lip {k : ℕ} (hk : 2 ≤ k) (u w : ℂ) : lev k u - lev k w ≤ 2 * ‖u - w‖ := by
  have h1 := Complex.re_le_norm (u - w)
  rw [Complex.sub_re] at h1
  have h2 := norm_sub_norm_le w u
  rw [norm_sub_rev] at h2
  have h3 := cos_ang_lt_one k
  have h4 := cos_ang_pos hk
  have h5 : Real.cos (ang k) * (‖w‖ - ‖u‖) ≤ ‖u - w‖ := by
    calc _ ≤ Real.cos (ang k) * ‖u - w‖ := by gcongr
      _ ≤ 1 * ‖u - w‖ := by gcongr
      _ = _ := one_mul _
  unfold lev; linarith

theorem lev_add {k : ℕ} (hk : 2 ≤ k) (u : ℂ) {t : ℝ} (ht : 0 ≤ t) : lev k u ≤ lev k (u + t) := by
  have h1 := norm_add_le u (t : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg ht] at h1
  have h3 := cos_ang_lt_one k
  have h4 := cos_ang_pos hk
  have h5 := mul_le_mul_of_nonneg_left h1 h4.le
  unfold lev; rw [Complex.add_re, Complex.ofReal_re]
  nlinarith

/-- The push for `f`, as a map on `[0,1]^{n+1}`. -/
theorem exists_push (f : MvPolynomial (Fin n) ℂ) {a ω : ℂ} (hω : ω ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (hmiss : ∀ s ∈ cReg a ω 0 (-ang k) (ang k), s ∉ (trivEt n).KD f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : (Fin (n + 1) → ℝ) → (Fin n → ℂ), Geo.SA Set.univ Q ∧ ContinuousOn Q (box n 1) ∧
      (∀ x ∈ cube n, Q (Fin.cons 0 x) = emb x) ∧
      (∀ u ∈ box n 1, ∀ j : Fin n, (u j.succ = 0 ∨ u j.succ = 1) → Q u j = (u j.succ : ℂ)) ∧
      ∀ x ∈ cube n, lev k (ω * (ev f (Q (Fin.cons 1 x)) - a)) ≤ δ := by
  have hk0 := ang_pos k
  have hkπ : ang k < Real.pi := by linarith [ang_le hk, Real.pi_pos]
  have hm0 : ∀ t : ℂ, mob 0 t = t := fun t => by simp [mob]
  have hfin := (R.etKDFinite n n (trivEt n) (affU a ω f) (R.qbarCoeffs _)).1
  have hmiss' : ∀ b ∈ (trivEt n).KD (affU a ω f), b ∉ closedCone (-ang k) (ang k) := by
    intro s hsK hs
    refine hmiss (a + ω⁻¹ * s) ?_ (R.KD_affU _ a hω f hsK)
    show mob 0 (ω * (a + ω⁻¹ * s - a)) ∈ closedCone _ _
    rwa [add_sub_cancel_left, mul_inv_cancel_left₀ hω, hm0]
  obtain ⟨α₁, α₂, hα₁, hαγ, hγα, hα₂, hα⟩ := exists_enlarge hfin (by linarith) hkπ hmiss'
  obtain ⟨P, hPsa, hPc, -, hP0, hPs, -, hP1⟩ := R.etPush
    ⟨n, n, trivEt n, emb, sa_emb, by unfold emb; fun_prop, fun _ _ => mem_univ _, fun _ _ _ => rfl,
      affU a ω f, 1, R.qbarCoeffs _, R.qbarCoeffs _⟩ 0 (R.mem_Qb _) (fun x _ => by simp)
    α₁ (-ang k) (ang k) α₂ hα₁ hαγ (by linarith) hγα hα₂
    (fun s hs hsK => hα s hsK (by rwa [hm0] at hs)) δ hδ
  simp only at P hPsa hPc hP0 hPs hP1
  refine ⟨fun u => P (u 0, Fin.tail u), ?_, ?_, fun x hx => ?_, fun u hu j hj => ?_, fun x hx => ?_⟩
  · unfold Fin.tail; sadef
  · refine hPc.comp ?_ fun u hu => ⟨(box_tail hu).1, (box_tail hu).2⟩
    exact ((continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply _)).continuousOn
  · simpa using hP0 x hx
  · exact hPs _ (box_tail hu).1 _ (box_tail hu).2 j hj
  · have h1 := hP1 x hx
    rw [hm0, ev_affU, mem_openCone_symm hk0.le hkπ.le] at h1
    simp only [Fin.cons_zero, Fin.tail_cons, lev]
    by_contra hcon
    push Not at hcon
    have h3 := h1 (by linarith)
    have h4 := Complex.re_le_norm (ω * (ev f (P (1, x)) - a))
    have h5 := mul_nonneg (cos_ang_pos hk).le (norm_nonneg (ω * (ev f (P (1, x)) - a)))
    linarith

/-! ## Stokes -/

/-- The face Jacobian of a semialgebraic homotopy is integrable. -/
theorem integrableOn_etFaceDet {Q : (Fin (n + 1) → ℝ) → (Fin n → ℂ)} (hQ : Geo.SA Set.univ Q)
    (hQc : ContinuousOn Q (box n 1)) : IntegrableOn (etFaceDet (trivEt n).c Q 1) (cube n) := by
  have hbox : box n 1 = S4.Cube (n + 1) := by
    have : (Fin.cons (1 : ℝ) 1 : Fin (n + 1) → ℝ) = 1 := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [box, this]
  have hc : ContinuousOn (Φe (1 : MvPolynomial (Fin n) ℂ) Q) (S4.Cube (n + 1)) :=
    continuousOn_Φe 1 (hbox ▸ hQc)
  have hFT := R.S4.goodClass_sac.faceTame
    ⟨R.sa_Φe (U := (1 : MvPolynomial (Fin n) ℂ)) (R.qbarCoeffs _) hQ, hc⟩
  have hT := hFT.2 0 1 (by simp)
  refine (S4.integrableOn_covdet hT (ℓe (trivEt n).c)).congr_fun_ae ?_
  filter_upwards [hT.2.some.ae_diff] with y hy
  have h := fintC_eq_etFace (X := fun _ => 1) (B := 1) (trivEt n).c hy
  simp only [S4.FintC, ae', ev, map_one, one_mul] at h
  have hf : ∀ y : Fin n → ℝ, S4.face (0 : Fin (n + 1)) 1 y = Fin.cons 1 y := fun y => by
    rw [S4.face, Fin.insertNth_zero]; rfl
  simp only [hf] at h
  exact h

theorem etFaceDet_zero {Q : (Fin (n + 1) → ℝ) → (Fin n → ℂ)}
    (hQ0 : ∀ x ∈ cube n, Q (Fin.cons 0 x) = emb x) {x : Fin n → ℝ}
    (hx : x ∈ Set.pi univ fun _ : Fin n => Ioo (0 : ℝ) 1) : etFaceDet (trivEt n).c Q 0 x = 1 := by
  have ho : IsOpen (Set.pi univ fun _ : Fin n => Ioo (0 : ℝ) 1) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hsub : (Set.pi univ fun _ : Fin n => Ioo (0 : ℝ) 1) ⊆ cube n := fun x hx =>
    ⟨fun j => (hx j trivial).1.le, fun j => (hx j trivial).2.le⟩
  unfold etFaceDet faceDet
  have hfd : ∀ j : Fin n, fderiv ℝ (fun y : Fin n → ℝ => Q (Fin.cons 0 y) ((trivEt n).c j)) x
      = fderiv ℝ (fun y : Fin n → ℝ => ((y j : ℝ) : ℂ)) x := fun j =>
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [ho.mem_nhds hx] with y hy
      rw [hQ0 y (hsub hy)]; rfl)
  have hd : ∀ j k : Fin n, fderiv ℝ (fun y : Fin n → ℝ => ((y j : ℝ) : ℂ)) x
      (Pi.single k 1) = if j = k then 1 else 0 := by
    intro j k
    rw [show (fun y : Fin n → ℝ => ((y j : ℝ) : ℂ)) = ⇑(Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) from rfl,
      ContinuousLinearMap.fderiv]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  convert Matrix.det_one (n := Fin n) (R := ℂ) using 2
  ext j k
  rw [Matrix.of_apply, hfd j, hd j k, Matrix.one_apply]

/-- A test function equal to `1/(s - ·)` on the disc of radius `R`. -/
theorem exists_test {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : R + 2 < ‖s‖) :
    ∃ X : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) X ∧ HasCompactSupport X ∧
      ∀ w, ‖w‖ ≤ R → X w = (s - w)⁻¹ ∧ dbar X w = 0 := by
  let b : ContDiffBump (0 : ℂ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hne : ∀ w ∈ closedBall (0 : ℂ) (R + 2), s - w ≠ 0 := by
    intro w hw h
    rw [mem_closedBall_zero_iff, ← sub_eq_zero.1 h] at hw; linarith
  refine ⟨fun w => cutC b w * (s - w)⁻¹, ?_, (hasCompactSupport_cutC b).mul_right, fun w hw => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ tsupport (cutC b)
    · exact (contDiff_cutC b).contDiffAt.mul
        ((contDiffAt_const.sub contDiffAt_id).inv (hne w (tsupport_cutC b hw)))
    · have : (fun w => cutC b w * (s - w)⁻¹) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with z hz
        rw [hz]; simp
      exact contDiffAt_const.congr_of_eventuallyEq this
  · have hwb : w ∈ ball (0 : ℂ) (R + 1) := by rw [mem_ball_zero_iff]; linarith
    have hev : (fun w => cutC b w * (s - w)⁻¹) =ᶠ[𝓝 w] fun w => (s - w)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds hwb] with z hz
      rw [cutC, b.one_of_mem_closedBall (ball_subset_closedBall hz)]; simp
    refine ⟨hev.self_of_nhds, ?_⟩
    have hd : DifferentiableAt ℂ (fun w => (s - w)⁻¹) w :=
      (differentiableAt_id.const_sub s).inv (hne w (by rw [mem_closedBall_zero_iff]; linarith))
    rw [dbar, hev.fderiv_eq, (hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp only [ContinuousLinearMap.coe_restrictScalars']
    have : fderiv ℂ (fun w => (s - w)⁻¹) w Complex.I
        = Complex.I * fderiv ℂ (fun w => (s - w)⁻¹) w 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [this, ← mul_assoc, Complex.I_mul_I]; ring

/-- For large `|s|` the Cauchy transform of `g` does not change when the cube is pushed. -/
theorem transform_push {Q : (Fin (n + 1) → ℝ) → (Fin n → ℂ)} (hQ : Geo.SA Set.univ Q)
    (hQc : ContinuousOn Q (box n 1)) (hQ0 : ∀ x ∈ cube n, Q (Fin.cons 0 x) = emb x)
    (hQs : ∀ u ∈ box n 1, ∀ j : Fin n, (u j.succ = 0 ∨ u j.succ = 1) → Q u j = (u j.succ : ℂ))
    (g : MvPolynomial (Fin n) ℂ) {B : ℝ} (hB : 0 < B) (hg : ∀ u ∈ box n 1, ‖ev g (Q u)‖ ≤ B)
    {s : ℂ} (hs : B + 2 < ‖s‖) :
    ∫ x in cube n, (s - ev g (Q (Fin.cons 1 x)))⁻¹ * etFaceDet (trivEt n).c Q 1 x
      = ∫ x in cube n, (s - evR g x)⁻¹ := by
  obtain ⟨X, hX, hXc, hXe⟩ := exists_test hB hs
  have h := (R.etStokes n n (trivEt n) g 1 (R.qbarCoeffs _) (R.qbarCoeffs _) 1 Q one_pos hQ
    (by simpa using hQc) (fun _ _ => mem_univ _)
    (fun u hu => hQs u (by simpa using hu))).2 X hX hXc
  simp only [Rat.cast_one] at h
  have hev1 : ∀ z : Fin n → ℂ, ev 1 z = 1 := fun z => map_one _
  rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
    rw [(hXe _ (hg u hu)).2, zero_mul]] at h
  simp only [hev1, mul_one] at h
  have e1 : ∫ x in cube n, (s - ev g (Q (Fin.cons 1 x)))⁻¹ * etFaceDet (trivEt n).c Q 1 x
      = ∫ x in cube n, X (ev g (Q (Fin.cons 1 x))) * etFaceDet (trivEt n).c Q 1 x :=
    setIntegral_congr_fun measurableSet_Icc fun x hx => by
      simp only [(hXe _ (hg _ (cons_mem_box (t := 1) (by simp) hx))).1]
  have e2 : ∫ x in cube n, X (ev g (Q (Fin.cons 0 x))) * etFaceDet (trivEt n).c Q 0 x
      = ∫ x in cube n, (s - evR g x)⁻¹ := by
    rw [← setIntegral_congr_set (cube_ae_eq n), ← setIntegral_congr_set (cube_ae_eq n)]
    have ho : IsOpen (Set.pi univ fun _ : Fin n => Ioo (0 : ℝ) 1) :=
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    refine setIntegral_congr_fun ho.measurableSet fun x hx => ?_
    have hx' : x ∈ cube n := ⟨fun j => (hx j trivial).1.le, fun j => (hx j trivial).2.le⟩
    have h1 := (hXe _ (hg _ (cons_mem_box (t := 0) (by simp) hx'))).1
    rw [hQ0 x hx', ev_emb] at h1
    simp only [etFaceDet_zero hQ0 hx, mul_one, hQ0 x hx', ev_emb, h1]
  rw [e1, ← e2]
  exact (sub_eq_zero.1 h.symm)

/-! ## Uniform bounds for the germs near a point (replaces paper, Lemma `lem:transport`) -/

theorem isCompact_box' (n : ℕ) : IsCompact (box n 1) := isCompact_Icc

variable {T : Type*} [TopologicalSpace T] {G : T → MvPolynomial (Fin n) ℂ}

/-- Let `s₀` be no exceptional value of `G t₀`. For `t` near `t₀` the germs of the `G t` with
`ρ(G t) ≤ r` are bounded near `s₀`, in `|s| > r`, by a constant independent of `t`. -/
theorem local_bound (hG : Continuous fun p : T × (Fin n → ℂ) => ev (G p.1) p.2) (t₀ : T) {r : ℝ}
    (hr : 0 ≤ r) {s₀ : ℂ} (hs₀ : s₀ ∉ (trivEt n).KD (G t₀)) (hs₀0 : s₀ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, limsupRoot (unifMom (G t)) ≤ r →
      ∀ s ∈ ball s₀ ε, r < ‖s‖ → ‖germ (unifMom (G t)) s‖ ≤ C := by
  obtain ⟨a, ω, k, -, -, hω0, hk, hmem, hmiss, hout⟩ := exists_cone_outward
    (R.etKDFinite n n (trivEt n) (G t₀) (R.qbarCoeffs _)).1 hs₀ hs₀0
  have hk0 := ang_pos k
  have hkπ : ang k ≤ Real.pi := by linarith [ang_le hk, Real.pi_pos]
  have hω1 : 0 < ‖ω‖ := norm_pos_iff.2 hω0
  set L := lev k (ω * (s₀ - a)) with hLdef
  have hL : 0 < L := by
    have hmem : mob 0 (ω * (s₀ - a)) ∈ openCone (-ang k) (ang k) := hmem
    rw [show mob 0 (ω * (s₀ - a)) = ω * (s₀ - a) by simp [mob], mem_openCone_symm hk0.le hkπ] at hmem
    rw [hLdef, lev]; linarith
  obtain ⟨Q, hQsa, hQc, hQ0, hQs, hQ1⟩ := exists_push (G t₀) hω0 hk hmiss (half_pos hL)
  set D := etFaceDet (trivEt n).c Q 1 with hD
  have hDi : IntegrableOn D (cube n) := integrableOn_etFaceDet hQsa hQc
  have hKc : IsCompact (Q '' box n 1) := (isCompact_box' n).image_of_continuousOn hQc
  set η := L / (16 * ‖ω‖) with hη
  have hη0 : 0 < η := by positivity
  have hlevc : Continuous fun s : ℂ => lev k (ω * (s - a)) := by unfold lev; fun_prop
  have hnh : {s : ℂ | 3 / 4 * L < lev k (ω * (s - a))} ∩ {s | 0 < (ω * s).re} ∈ 𝓝 s₀ :=
    inter_mem ((isOpen_lt continuous_const hlevc).mem_nhds (by
      change 3 / 4 * L < L; linarith)) ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hout)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnh
  have hN : ∀ᶠ t in 𝓝 t₀, ∀ z ∈ Q '' box n 1, ‖ev (G t) z - ev (G t₀) z‖ < η := by
    refine hKc.eventually_forall_of_forall_eventually fun z hz => ?_
    have hc : Continuous fun p : T × (Fin n → ℂ) => ‖ev (G p.1) p.2 - ev (G t₀) p.2‖ :=
      (hG.sub ((MvPolynomial.continuous_eval (G t₀)).comp continuous_snd)).norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hη0)
  refine ⟨ε, hε, η⁻¹ * ∫ x in cube n, ‖D x‖, ?_⟩
  filter_upwards [hN] with t ht hρ s hs hsr
  obtain ⟨hs1, hs2⟩ := hball hs
  have hs1 : 3 / 4 * L < lev k (ω * (s - a)) := hs1
  have hs2 : 0 < (ω * s).re := hs2
  -- the ray
  set γ : ℝ → ℂ := fun τ => s + ω⁻¹ * τ with hγ
  set h : (Fin n → ℝ) → ℂ := fun x => ev (G t) (Q (Fin.cons 1 x)) with hh
  have hQ1mem : ∀ x ∈ cube n, (Fin.cons 1 x : Fin (n + 1) → ℝ) ∈ box n 1 := fun x hx =>
    cons_mem_box (by simp) hx
  have hfar : ∀ τ : ℝ, 0 ≤ τ → ∀ x ∈ cube n, η ≤ ‖γ τ - h x‖ := by
    intro τ hτ x hx
    set w := ev (G t₀) (Q (Fin.cons 1 x)) with hw
    have e1 : ω * (γ τ - a) = ω * (s - a) + τ := by simp only [hγ]; field_simp; ring
    have e2 := lev_add hk (ω * (s - a)) hτ
    have e3 := hQ1 x hx
    have e4 := lev_lip hk (ω * (γ τ - a)) (ω * (w - a))
    have e5 : ω * (γ τ - a) - ω * (w - a) = ω * (γ τ - w) := by ring
    rw [e5, norm_mul, e1] at e4
    have e6 : 2 * η ≤ ‖γ τ - w‖ := by
      have : L / 4 ≤ 2 * (‖ω‖ * ‖γ τ - w‖) := by linarith
      rw [hη]
      rw [show 2 * (L / (16 * ‖ω‖)) = L / 8 / ‖ω‖ by field_simp; ring, div_le_iff₀ hω1]
      linarith
    have e7 := ht _ (mem_image_of_mem Q (hQ1mem x hx))
    have e8 := norm_sub_norm_le (γ τ - w) (h x - w)
    rw [sub_sub_sub_cancel_right] at e8
    have e9 : ‖h x - w‖ < η := e7
    linarith
  have hγn : ∀ τ : ℝ, 0 ≤ τ → ‖s‖ ≤ ‖γ τ‖ := by
    intro τ hτ
    have h1 : ω * γ τ = ω * s + τ := by simp only [hγ]; field_simp
    have h2 : ‖ω * s‖ ≤ ‖ω * γ τ‖ := by
      rw [h1]
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      nlinarith [mul_nonneg hs2.le hτ]
    rw [norm_mul, norm_mul] at h2
    exact le_of_mul_le_mul_left h2 hω1
  -- the two functions
  have hhc : ContinuousOn h (cube n) := by
    refine (MvPolynomial.continuous_eval (G t)).comp_continuousOn (hQc.comp ?_ hQ1mem)
    refine (continuous_pi fun i => ?_ :
      Continuous fun x : Fin n → ℝ => (Fin.cons 1 x : Fin (n + 1) → ℝ)).continuousOn
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using continuous_const
    · simpa using continuous_apply j
  have hhm : AEStronglyMeasurable h (volume.restrict (cube n)) :=
    hhc.aestronglyMeasurable measurableSet_Icc
  set O : Set ℂ := (h '' cube n)ᶜ with hO
  have hOo : IsOpen O := ((isCompact_Icc : IsCompact (cube n)).image_of_continuousOn hhc).isClosed.isOpen_compl
  set e : ℂ → ℂ := fun z => ∫ x in cube n, (z - h x)⁻¹ * D x with he
  have hed : DifferentiableOn ℂ e O := by
    intro z hz
    obtain ⟨κ, hκ, hκO⟩ := Metric.isOpen_iff.1 hOo z hz
    refine (differentiableAt_transform hhm hDi hκ ?_).differentiableWithinAt
    refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_)
    by_contra hcon
    push Not at hcon
    exact hκO (show h x ∈ ball z κ by rwa [mem_ball, dist_comm, dist_eq_norm]) ⟨x, hx, rfl⟩
  obtain ⟨R₀, hR₀, hR₀b⟩ := exists_bound_cube (G t)
  obtain ⟨hMb, hMe⟩ := germ_unifMom (G t) hR₀.le hR₀b
  obtain ⟨q, hq1, hq2⟩ := exists_between hsr
  obtain ⟨C', -, hC'⟩ := bound_of_limsupRoot_lt hMb hR₀.le (hρ.trans_lt hq1)
  have hHd := differentiableOn_germ (hr.trans_lt hq1) hC'
  have hqo : IsOpen {s : ℂ | q < ‖s‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨B₀, hB₀⟩ := (isCompact_box' n).exists_bound_of_continuousOn
    ((MvPolynomial.continuous_eval (G t)).comp_continuousOn hQc)
  set B := max B₀ 1 with hBdef
  have hB0 : 0 < B := lt_max_of_lt_right one_pos
  have hB : ∀ u ∈ box n 1, ‖ev (G t) (Q u)‖ ≤ B := fun u hu => (hB₀ u hu).trans (le_max_left _ _)
  set S := max (B + 2) R₀ with hS
  have hS0 : 0 < S := lt_max_of_lt_right hR₀
  have hbig : ∀ z : ℂ, S < ‖z‖ → e z = germ (unifMom (G t)) z := fun z hz => by
    rw [hMe z ((le_max_right _ _).trans_lt hz)]
    exact transform_push hQsa hQc hQ0 hQs (G t) hB0 hB ((le_max_left _ _).trans_lt hz)
  set τ₁ := ‖ω‖ * (S + ‖s‖ + 1) with hτ₁
  have hτ₁0 : 0 ≤ τ₁ := by positivity
  have hτ₁S : S < ‖γ τ₁‖ := by
    have h1 : ‖ω⁻¹ * (τ₁ : ℂ)‖ = S + ‖s‖ + 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ₁0, hτ₁]
      field_simp
    have h2 := norm_sub_le (γ τ₁) s
    have h3 : γ τ₁ - s = ω⁻¹ * τ₁ := by simp only [hγ]; ring
    rw [h3, h1] at h2
    linarith
  have hev : e =ᶠ[𝓝 (γ τ₁)] germ (unifMom (G t)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hτ₁S] with z hz
      using hbig z hz
  have hpre : IsPreconnected (γ '' Ici 0) :=
    isPreconnected_Ici.image _ (by simp only [hγ]; fun_prop)
  have hes : e s = germ (unifMom (G t)) s := by
    have := ((hed.analyticOnNhd hOo).mono (s := γ '' Ici 0) (by
        rintro _ ⟨τ, hτ, rfl⟩ ⟨x, hx, hxe⟩
        have := hfar τ hτ x hx
        rw [hxe, sub_self, norm_zero] at this; linarith)).eqOn_of_preconnected_of_eventuallyEq
      ((hHd.analyticOnNhd hqo).mono (by
        rintro _ ⟨τ, hτ, rfl⟩; exact hq2.trans_le (hγn τ hτ))) hpre ⟨τ₁, hτ₁0, rfl⟩ hev
      ⟨0, self_mem_Ici, rfl⟩
    simpa [hγ] using this
  rw [← hes, he, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hDi.norm.const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_)
  rw [norm_mul, norm_inv]
  have := hfar 0 le_rfl x hx
  simp only [hγ, Complex.ofReal_zero, mul_zero, add_zero] at this
  gcongr

/-! ## Lower semicontinuity (paper, Proposition `prop:lsc`) -/

/-- `ρ(G t) ≤ r` is a closed condition on `t`. -/
theorem isClosed_rho_le [FirstCountableTopology T] [LocallyCompactSpace T]
    (hG : Continuous fun p : T × (Fin n → ℂ) => ev (G p.1) p.2) (r : ℝ) :
    IsClosed {t | limsupRoot (unifMom (G t)) ≤ r} := by
  rw [← closure_subset_iff_isClosed]
  intro t₀ ht₀
  have hfr : ∃ᶠ t in 𝓝 t₀, limsupRoot (unifMom (G t)) ≤ r := mem_closure_iff_frequently.1 ht₀
  have hnn : ∀ f : MvPolynomial (Fin n) ℂ, 0 ≤ limsupRoot (unifMom f) := fun f => by
    obtain ⟨R, hR, hf⟩ := exists_bound_cube f
    exact limsupRoot_nonneg (germ_unifMom f hR.le hf).1 hR.le
  have hr : 0 ≤ r := by
    obtain ⟨t, ht⟩ := hfr.exists
    exact (hnn _).trans ht
  refine le_of_forall_gt_imp_ge_of_dense (a₁ := limsupRoot (unifMom (G t₀))) fun r₂ hr₂ => ?_
  -- a circle which misses the exceptional set
  have hfin := (R.etKDFinite n n (trivEt n) (G t₀) (R.qbarCoeffs _)).1
  obtain ⟨r', hr', hr'E⟩ : ∃ r' ∈ Ioo r r₂, r' ∉ norm '' (trivEt n).KD (G t₀) :=
    ((Ioo_infinite hr₂).sdiff (hfin.image norm)).nonempty
  have hr'0 : 0 < r' := hr.trans_lt hr'.1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, limsupRoot (unifMom (G t)) ≤ r →
      ∀ s ∈ sphere (0 : ℂ) r', ‖germ (unifMom (G t)) s‖ ≤ C := by
    refine (isCompact_sphere (0 : ℂ) r').induction_on
      (p := fun A => ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, limsupRoot (unifMom (G t)) ≤ r →
        ∀ s ∈ A, ‖germ (unifMom (G t)) s‖ ≤ C) ?_ ?_ ?_ ?_
    · exact ⟨0, Eventually.of_forall fun t _ s hs => absurd hs (notMem_empty s)⟩
    · rintro A A' hAA' ⟨C, hC⟩
      exact ⟨C, hC.mono fun t ht hρ s hs => ht hρ s (hAA' hs)⟩
    · rintro A A' ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨max C C', ?_⟩
      filter_upwards [hC, hC'] with t ht ht' hρ s hs
      rcases hs with hs | hs
      · exact (ht hρ s hs).trans (le_max_left _ _)
      · exact (ht' hρ s hs).trans (le_max_right _ _)
    · intro s₀ hs₀
      have hn : ‖s₀‖ = r' := mem_sphere_zero_iff_norm.1 hs₀
      obtain ⟨ε, hε, C, hC⟩ := local_bound hG t₀ hr (s₀ := s₀) (fun h => hr'E ⟨s₀, h, hn⟩)
        (norm_pos_iff.1 (hn ▸ hr'0))
      refine ⟨ball s₀ ε ∩ sphere 0 r', inter_mem
        (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin, C, ?_⟩
      filter_upwards [hC] with t ht hρ s hs
      refine ht hρ s hs.1 ?_
      rw [mem_sphere_zero_iff_norm.1 hs.2]; exact hr'.1
  -- the bound for the moments passes to the limit
  have key : ∀ m, ‖unifMom (G t₀) m‖ ≤ (r' * C) * r' ^ m := by
    intro m
    have hc : Continuous fun t => ‖unifMom (G t) m‖ := by
      refine (continuous_parametric_integral_of_continuous
        (f := fun t (x : Fin n → ℝ) => evR (G t) x ^ m) ?_ isCompact_Icc).norm
      have h1 : Continuous fun p : T × (Fin n → ℝ) => (p.1, emb p.2) := by
        unfold emb; fun_prop
      exact (hG.comp h1).pow m
    have hcl : IsClosed {t | ‖unifMom (G t) m‖ ≤ (r' * C) * r' ^ m} :=
      isClosed_le hc continuous_const
    refine hcl.closure_subset (mem_closure_iff_frequently.2 ?_)
    refine (hfr.and_eventually hC).mono fun t ht => ?_
    obtain ⟨hρ, hb⟩ := ht
    obtain ⟨R₀, hR₀, hR₀b⟩ := exists_bound_cube (G t)
    obtain ⟨q, hq1, hq2⟩ := exists_between hr'.1
    obtain ⟨C', -, hC'⟩ := bound_of_limsupRoot_lt (germ_unifMom (G t) hR₀.le hR₀b).1 hR₀.le
      (hρ.trans_lt hq1)
    exact coeff_le_of_germ_le (hr.trans_lt hq1) hC' hq2
      (fun s hs => hb hρ s (mem_sphere_zero_iff_norm.2 hs)) m
  exact (limsupRoot_le hr'0.le key).trans hr'.2.le

/-! ## The space of polynomials of degree at most `d` -/

/-- The exponents of degree at most `d`. -/
abbrev Expo (n d : ℕ) : Type := {σ : Fin n →₀ ℕ // σ.degree ≤ d}

instance (n d : ℕ) : Fintype (Expo n d) := (Finsupp.finite_of_degree_le d).fintype

/-- The polynomial with coefficients `c`. -/
def polyOf {n d : ℕ} (c : Expo n d → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ σ, MvPolynomial.monomial σ.1 (c σ)

theorem coeff_polyOf {d : ℕ} (c : Expo n d → ℂ) (σ : Expo n d) : (polyOf c).coeff σ.1 = c σ := by
  classical
  simp only [polyOf, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    exact fun h => hτ (Subtype.ext h)
  · simp

theorem polyOf_coeff {d : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f.totalDegree ≤ d) :
    polyOf (fun σ : Expo n d => f.coeff σ.1) = f := by
  classical
  ext τ
  by_cases hτ : τ.degree ≤ d
  · exact coeff_polyOf _ ⟨τ, hτ⟩
  · rw [polyOf, MvPolynomial.coeff_sum, Finset.sum_eq_zero, MvPolynomial.coeff_eq_zero_of_totalDegree_lt]
    · rw [Finsupp.degree_apply] at hτ; omega
    · intro σ _
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      rintro rfl; exact hτ σ.2

theorem ev_polyOf {d : ℕ} (c : Expo n d → ℂ) (z : Fin n → ℂ) :
    ev (polyOf c) z = ∑ σ, c σ * ∏ j, z j ^ σ.1 j := by
  rw [ev, polyOf, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

theorem continuous_ev_polyOf (n d : ℕ) :
    Continuous fun p : (Expo n d → ℂ) × (Fin n → ℂ) => ev (polyOf p.1) p.2 := by
  simp only [ev_polyOf]; fun_prop

/-- **Proposition `prop:lsc`**: `ρ(f) = limsup |∫ f^m|^{1/m}` is lower semicontinuous on the space of
polynomials of degree at most `d` (with the coefficients as coordinates). -/
theorem lowerSemicontinuous_rho (n d : ℕ) :
    LowerSemicontinuous fun c : Expo n d → ℂ => limsupRoot (unifMom (polyOf c)) :=
  lowerSemicontinuous_iff_isClosed_preimage.2 fun r =>
    isClosed_rho_le (continuous_ev_polyOf n d) r

/-- `ρ(λ f) ≤ |λ| ρ(f)`. -/
theorem rho_smul_le (f : MvPolynomial (Fin n) ℂ) (l : ℂ) :
    limsupRoot (unifMom (l • f)) ≤ ‖l‖ * limsupRoot (unifMom f) := by
  obtain ⟨R, hR, hf⟩ := exists_bound_cube f
  have hb := (germ_unifMom f hR.le hf).1
  have h0 := limsupRoot_nonneg hb hR.le
  have hm : ∀ m, unifMom (l • f) m = l ^ m * unifMom f m := fun m => by
    rw [unifMom, unifMom, ← integral_const_mul]
    congr 1; funext x
    rw [evR, MvPolynomial.smul_eval, mul_pow]; rfl
  have key : ∀ ε, limsupRoot (unifMom f) < ε → limsupRoot (unifMom (l • f)) ≤ ‖l‖ * ε := by
    intro ε hε
    obtain ⟨C, -, hC⟩ := bound_of_limsupRoot_lt hb hR.le hε
    refine limsupRoot_le (C := C) (mul_nonneg (norm_nonneg _) (h0.trans hε.le)) fun m => ?_
    rw [hm, norm_mul, norm_pow, mul_pow]
    calc _ ≤ ‖l‖ ^ m * (C * ε ^ m) := by gcongr; exact hC m
      _ = _ := by ring
  have ht : Tendsto (fun ε : ℝ => ‖l‖ * ε) (𝓝[>] limsupRoot (unifMom f))
      (𝓝 (‖l‖ * limsupRoot (unifMom f))) :=
    ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

/-- **Theorem `thm:uniform`**, from the positivity for a single polynomial. -/
theorem theorem_uniform_of (hP : ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℂ), f ≠ 0 →
      0 < limsupRoot fun m => ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m) (n d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : MvPolynomial (Fin n) ℂ, f.totalDegree ≤ d →
      ∀ x ∈ Icc (0 : Fin n → ℝ) 1,
        c * ‖evR f x‖ ≤ limsupRoot fun m => ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m := by
  -- the minimum on the unit sphere
  obtain ⟨c₀, hc₀, hmin⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ sphere (0 : Expo n d → ℂ) 1,
      c₀ ≤ limsupRoot (unifMom (polyOf c)) := by
    rcases (sphere (0 : Expo n d → ℂ) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun c hc => absurd (h ▸ hc) (notMem_empty c)⟩
    · obtain ⟨c, hc, hcm⟩ := ((lowerSemicontinuous_rho n d).lowerSemicontinuousOn _).exists_isMinOn h
        (isCompact_sphere _ _)
      refine ⟨_, hP n (polyOf c) fun h0 => ?_, fun c' hc' => hcm hc'⟩
      have : c = 0 := funext fun σ => by rw [← coeff_polyOf c σ, h0]; simp
      rw [this] at hc; simp at hc
  set K : ℝ := Fintype.card (Expo n d) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨c₀ / K, by positivity, fun f hf x hx => ?_⟩
  set c : Expo n d → ℂ := fun σ => f.coeff σ.1 with hc
  have hfc : polyOf c = f := polyOf_coeff hf
  have hsup : ‖evR f x‖ ≤ K * ‖c‖ := by
    rw [← ev_emb, ← hfc, ev_polyOf]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _σ : Expo n d, ‖c‖ := Finset.sum_le_sum fun σ _ => by
          rw [norm_mul, norm_prod]
          refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
            (fun j _ => norm_nonneg _) fun j _ => ?_)).trans (norm_le_pi_norm c σ)
          rw [norm_pow, emb, Complex.norm_real, Real.norm_of_nonneg (hx.1 j)]
          exact pow_le_one₀ (hx.1 j) (hx.2 j)
      _ = Fintype.card (Expo n d) * ‖c‖ := by simp
      _ ≤ K * ‖c‖ := by gcongr; linarith
  have hmain : c₀ * ‖c‖ ≤ limsupRoot (unifMom f) := by
    rcases eq_or_ne c 0 with h0 | h0
    · rw [h0, norm_zero, mul_zero]
      obtain ⟨R, hR, hfR⟩ := exists_bound_cube f
      exact limsupRoot_nonneg (germ_unifMom f hR.le hfR).1 hR.le
    · have hn : 0 < ‖c‖ := norm_pos_iff.2 h0
      set l : ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) with hl
      have hln : ‖l‖ = ‖c‖⁻¹ := by
        rw [hl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 := hmin (l • c) (by
        rw [mem_sphere_zero_iff_norm, norm_smul, hln, inv_mul_cancel₀ hn.ne'])
      have h2 : polyOf (l • c) = l • f := by
        rw [← hfc, polyOf, polyOf, Finset.smul_sum]
        exact Finset.sum_congr rfl fun σ _ => by rw [MvPolynomial.smul_monomial]; rfl
      rw [h2] at h1
      have h3 := h1.trans (rho_smul_le f l)
      rwa [hln, ← div_eq_inv_mul, le_div_iff₀ hn] at h3
  calc c₀ / K * ‖evR f x‖ ≤ c₀ / K * (K * ‖c‖) := by gcongr
    _ = c₀ * ‖c‖ := by field_simp
    _ ≤ _ := hmain

/-- **Theorem `thm:uniform`**: for all `n`, `d` there is a `c > 0` such that for every
`f ∈ ℂ[x₁, …, xₙ]` of degree at most `d`,
`limsup |∫_{[0,1]^n} f^m dx|^{1/m} ≥ c max_{[0,1]^n} |f|`. -/
theorem theorem_uniform (n d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : MvPolynomial (Fin n) ℂ, f.totalDegree ≤ d →
      ∀ x ∈ Icc (0 : Fin n → ℝ) 1,
        c * ‖evR f x‖ ≤ limsupRoot fun m => ∫ x in Icc (0 : Fin n → ℝ) 1, evR f x ^ m :=
  theorem_uniform_of (fun _ _ hf => corollary_cubegrowth (fun f h => poly_growth f h) hf) n d

end SemialgMoments

end
