module

public import SemialgMoments.AlgThm

/-!
# Algebraic generating functions of moments which are algebraic up to a common factor
(paper, proof of `thm:weights` (ii))

Let `M ≠ 0` be such that `M ℚ̄ ∩ π𝒫 = 0` and suppose that `M_m ∈ M ℚ̄` for all `m`. We follow the proof
of Theorem 1.6 for `H/M`: `weights_rational_of_algebraic` (from the jump lemma) and
`weights_moments_eq_zero`: if all level sets of `f` have mass zero and the generating function is
algebraic, then all moments vanish.
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-- `q Φ/M - p` tends to `0` at infinity, with `p` the polynomial part. -/
theorem weights_exists_polynomial_part (hn : Nice f g R) {M : ℂ} {q : Polynomial ℂ} (hq : QPoly q)
    (hm : ∀ m, M⁻¹ * mom f g m ∈ KZ.Qbar) : ∃ p : Polynomial ℂ, QPoly p ∧
      Tendsto (fun s => q.eval s * (M⁻¹ * Phi volume f g s) - p.eval s) (cobounded ℂ) (𝓝 0) := by
  let p : Polynomial ℂ := ∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff j) *
    ∑ i ∈ Finset.range j, Polynomial.C (M⁻¹ * mom f g i) * Polynomial.X ^ (j - 1 - i)
  refine ⟨p, fun i => ?_, ?_⟩
  · simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine sum_mem fun j _ => mul_mem (hq j) (sum_mem fun i _ => mul_mem (hm i) ?_)
    rw [Polynomial.coeff_X_pow]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  · have hfar : ∀ᶠ s : ℂ in cobounded ℂ, R < ‖s‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop R
    have h1 : (fun s => q.eval s * (M⁻¹ * Phi volume f g s) - p.eval s) =ᶠ[cobounded ℂ]
        fun s => ∑ j ∈ Finset.range (q.natDegree + 1),
          q.coeff j * (M⁻¹ * Phi volume f (fun x => f x ^ j * g x) s) := by
      filter_upwards [hfar] with s hs
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Phi_pow_mul hn _ hs, mul_sub, Finset.sum_sub_distrib]
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    refine Tendsto.congr' h1.symm ?_
    rw [← Finset.sum_const_zero (s := Finset.range (q.natDegree + 1)) (M := ℂ)]
    refine tendsto_finsetSum _ fun j _ => ?_
    have h2 := hn.pow_mul j
    -- `|Φ(s)| ≤ ‖g‖₁ / (|s| - R)`
    have h3 : ∀ᶠ s : ℂ in cobounded ℂ, ‖Phi volume f (fun x => f x ^ j * g x) s‖ ≤
        (‖s‖ - R)⁻¹ * ∫ x, ‖f x ^ j * g x‖ := by
      filter_upwards [hfar] with s hs
      rw [Phi, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (h2.int_g.norm.const_mul _) (ae_of_all _ fun x => ?_)
      rw [norm_mul, norm_inv]
      have hx := sub_norm_pos hn.bd (s := s) x
      have h0 : 0 < ‖s‖ - R := by linarith
      gcongr
    have h4 : Tendsto (fun s : ℂ => (‖s‖ - R)⁻¹ * ∫ x, ‖f x ^ j * g x‖) (cobounded ℂ) (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (-R) (tendsto_norm_cobounded_atTop (E := ℂ)))).mul_const
          (∫ x, ‖f x ^ j * g x‖)
      rw [zero_mul] at this
      exact this
    simpa using ((squeeze_zero_norm' h3 h4).const_mul M⁻¹).const_mul (q.coeff j)

/-- **Rationality**: if `M⁻¹ M_m ∈ ℚ̄` for all `m`, `Mℚ̄ ∩ π𝒫 = 0`, and `Φ/M` is algebraic, then
`Φ/M` is rational over `ℚ̄`. -/
theorem weights_rational_of_algebraic (hn : Nice f g R) {M : ℂ} (hM : M ≠ 0) (hMQ : ∀ a ∈ KZ.Qbar, piP (M * a) → a = 0) (hm : ∀ m, M⁻¹ * mom f g m ∈ KZ.Qbar) {d : ℕ}
    {Q : ℕ → Polynomial ℂ} (hQ : ∀ j, QPoly (Q j)) (hQd : Q (d + 1) ≠ 0) {T₀ : ℝ}
    (hrel : ∀ s, T₀ < ‖s‖ → ∑ j ∈ Finset.range (d + 2), (Q j).eval s * (M⁻¹ * Phi volume f g s) ^ j = 0) :
    ∃ p q : Polynomial ℂ, QPoly p ∧ QPoly q ∧ q ≠ 0 ∧ ∃ T : ℝ, ∀ s, T < ‖s‖ →
      q.eval s ≠ 0 ∧ M⁻¹ * Phi volume f g s = p.eval s / q.eval s := by
  classical
  obtain ⟨E, hE, hEQ, hloc⟩ := exists_isCont hn
  -- the relation persists
  have hper : ∀ V e, IsCont f g V e → ∀ s ∈ V,
      ∑ j ∈ Finset.range (d + 2), (Q j).eval s * (M⁻¹ * e s) ^ j = 0 := by
    intro V e h
    obtain ⟨z₀, hz₀, hzT, hev⟩ := h.far T₀
    refine ((show DifferentiableOn ℂ (fun s => ∑ j ∈ Finset.range (d + 2),
      (Q j).eval s * (M⁻¹ * e s) ^ j) V from DifferentiableOn.fun_sum fun j _ =>
        (Q j).differentiable.differentiableOn.mul ((h.diff.const_mul M⁻¹).pow j)).analyticOnNhd
      h.op).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
      (differentiableOn_const _ |>.analyticOnNhd h.op) h.conn hz₀ ?_
    filter_upwards [hev, (isOpen_lt continuous_const continuous_norm).mem_nhds hzT] with s h1 h2
    rw [h1]; exact hrel s h2
  -- two continuations agree
  have hagree : ∀ V e V' e', IsCont f g V e → IsCont f g V' e' → EqOn e e' (V ∩ V') := by
    intro V e V' e' h h'
    have hVV := h.op.inter h'.op
    set Z : Set ℂ := {s | (Q (d + 1)).eval s = 0} with hZ
    have hZf : Z.Finite := by simpa using Polynomial.finite_setOfPred_isRoot hQd
    have halg : ∀ V e, IsCont f g V e → ∀ s ∈ V, s ∈ KZ.Qbar → s ∉ Z → M⁻¹ * e s ∈ KZ.Qbar := by
      intro V e h s hs hsQ hsZ
      let P : Polynomial ℂ := ∑ j ∈ Finset.range (d + 2),
        Polynomial.C ((Q j).eval s) * Polynomial.X ^ j
      have hc : ∀ i, P.coeff i = if i ∈ Finset.range (d + 2) then (Q i).eval s else 0 := by
        intro i
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
      refine root_mem_qbar (p := P) (fun i => ?_) (fun h0 => ?_) ?_
      · rw [hc]; split_ifs
        · exact (hQ i).eval_mem hsQ
        · exact zero_mem _
      · have := hc (d + 1)
        rw [h0, Polynomial.coeff_zero, ite_eq_left (by simp)] at this
        exact hsZ this.symm
      · simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact hper V e h s hs
    have hpt : ∀ s ∈ (V ∩ V') ∩ ((KZ.Qbar : Set ℂ) ∩ Zᶜ), e s = e' s := by
      rintro s ⟨⟨h1, h2⟩, h3, h4⟩
      have h5 := hMQ _ (sub_mem (halg V e h s h1 h3 h4) (halg V' e' h' s h2 h3 h4)) (by
        have h6 := jump hn h h' h3 h1 h2
        rwa [← mul_sub, mul_inv_cancel_left₀ hM])
      rw [← mul_sub, mul_eq_zero, or_iff_right (inv_ne_zero hM)] at h5
      exact sub_eq_zero.1 h5
    have hdense : Dense ((KZ.Qbar : Set ℂ) ∩ Zᶜ) := by
      have := dense_Qbar.sdiff_finite hZf
      exact this
    intro s hs
    have hcl : s ∈ closure ((V ∩ V') ∩ ((KZ.Qbar : Set ℂ) ∩ Zᶜ)) :=
      hdense.open_subset_closure_inter hVV hs
    have hc1 : ContinuousWithinAt e ((V ∩ V') ∩ ((KZ.Qbar : Set ℂ) ∩ Zᶜ)) s :=
      (h.diff.continuousOn.continuousAt (h.op.mem_nhds hs.1)).continuousWithinAt
    have hc2 : ContinuousWithinAt e' ((V ∩ V') ∩ ((KZ.Qbar : Set ℂ) ∩ Zᶜ)) s :=
      (h'.diff.continuousOn.continuousAt (h'.op.mem_nhds hs.2)).continuousWithinAt
    have : (𝓝[(V ∩ V') ∩ ((KZ.Qbar : Set ℂ) ∩ Zᶜ)] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine tendsto_nhds_unique (hc1.tendsto.congr' ?_) hc2
    filter_upwards [self_mem_nhdsWithin] with t ht using hpt t ht
  -- the global continuation
  choose! V e hzV hcont using hloc
  let H : ℂ → ℂ := fun z => M⁻¹ * e z z
  have hHloc : ∀ z ∉ E, ∀ V' e', IsCont f g V' e' → z ∈ V' → H =ᶠ[𝓝 z] fun w => M⁻¹ * e' w := by
    intro z hz V' e' h' hz'
    filter_upwards [h'.op.mem_nhds hz', hE.isClosed.isOpen_compl.mem_nhds hz] with w hw hwE
    exact congrArg (M⁻¹ * ·) (hagree _ _ _ _ (hcont w hwE) h' ⟨hzV w hwE, hw⟩)
  have hHd : ∀ z ∉ E, DifferentiableAt ℂ H z := fun z hz =>
    (((hcont z hz).diff.differentiableAt
      ((hcont z hz).op.mem_nhds (hzV z hz))).const_mul M⁻¹).congr_of_eventuallyEq
      (hHloc z hz _ _ (hcont z hz) (hzV z hz))
  have hHrel : ∀ z ∉ E, ∑ j ∈ Finset.range (d + 2), (Q j).eval z * H z ^ j = 0 := fun z hz =>
    hper _ _ (hcont z hz) z (hzV z hz)
  obtain ⟨R₂, hR₂⟩ := hE.isBounded.exists_norm_le
  have hHfar : ∀ s, max R R₂ < ‖s‖ → H s = M⁻¹ * Phi volume f g s := by
    have hne : (Eᶜ : Set ℂ).Nonempty := hE.infinite_compl.nonempty
    obtain ⟨z, hz⟩ := hne
    obtain ⟨z₀, hz₀, hzT, hev⟩ := (hcont z hz).far (max R R₂)
    have hz₀E : z₀ ∉ E := fun h => absurd (hR₂ z₀ h) (not_le.2 ((le_max_right _ _).trans_lt hzT))
    have hop : IsOpen {s : ℂ | max R R₂ < ‖s‖} := isOpen_lt continuous_const continuous_norm
    exact ((show DifferentiableOn ℂ H {s : ℂ | max R R₂ < ‖s‖} from fun s hs =>
        (hHd s fun h => absurd (hR₂ s h)
          (not_le.2 ((le_max_right _ _).trans_lt hs))).differentiableWithinAt).analyticOnNhd
      hop).eqOn_of_preconnected_of_eventuallyEq
      ((show DifferentiableOn ℂ (fun s => M⁻¹ * Phi volume f g s) {s : ℂ | max R R₂ < ‖s‖} from fun s hs =>
        ((differentiableAt_Phi hn.meas_f hn.bd hn.int_g
          ((le_max_left _ _).trans_lt hs)).const_mul M⁻¹).differentiableWithinAt).analyticOnNhd hop)
      (isPreconnected_exterior _) hzT ((hHloc z₀ hz₀E _ _ (hcont z hz) hz₀).trans
        (hev.fun_comp (M⁻¹ * ·)))
  -- the common denominator
  let q : Polynomial ℂ := Q (d + 1) * ∏ a ∈ hE.toFinset, (Polynomial.X - Polynomial.C a) ^ 2
  have hqQ : QPoly q := by
    obtain ⟨q₁, hq₁⟩ := (hQ (d + 1)).mem_range
    let q₂ : Polynomial KZ.Qbar := ∏ a ∈ hE.toFinset.attach,
      (Polynomial.X - Polynomial.C ⟨a.1, hEQ (hE.mem_toFinset.1 a.2)⟩) ^ 2
    have : q = (q₁ * q₂).map (algebraMap KZ.Qbar ℂ) := by
      rw [Polynomial.map_mul, hq₁]
      simp only [q, q₂, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C]
      congr 1
      rw [← Finset.prod_attach]
      rfl
    rw [this]; exact qpoly_map _
  have hq0 : q ≠ 0 := mul_ne_zero hQd (Finset.prod_ne_zero_iff.2 fun a _ =>
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero a))
  have hqa : ∀ a ∈ E, ∃ q₁ : Polynomial ℂ, q = Q (d + 1) * ((Polynomial.X - Polynomial.C a) ^ 2 * q₁) :=
    fun a ha => ⟨∏ b ∈ hE.toFinset.erase a, (Polynomial.X - Polynomial.C b) ^ 2, by
      simp only [q]
      rw [Finset.mul_prod_erase _ (fun b => (Polynomial.X - Polynomial.C b) ^ 2)
        (hE.mem_toFinset.2 ha)]⟩
  -- `Q_{d+1} H` is locally bounded
  have hbound : ∀ z ∉ E, ‖(Q (d + 1)).eval z * H z‖ ≤ 1 + ∑ j ∈ Finset.range (d + 1),
      ‖(Q j).eval z * (Q (d + 1)).eval z ^ (d - j)‖ := by
    intro z hz
    refine root_bound ?_
    have h1 := hHrel z hz
    rw [Finset.sum_range_succ] at h1
    have h2 : ∑ j ∈ Finset.range (d + 1), (Q j).eval z * (Q (d + 1)).eval z ^ (d - j) *
        ((Q (d + 1)).eval z * H z) ^ j =
        (Q (d + 1)).eval z ^ d * ∑ j ∈ Finset.range (d + 1), (Q j).eval z * H z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have : (Q (d + 1)).eval z ^ d = (Q (d + 1)).eval z ^ (d - j) * (Q (d + 1)).eval z ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [this, mul_pow]; ring
    rw [h2, mul_pow]
    linear_combination (Q (d + 1)).eval z ^ d * h1
  let K : ℂ → ℂ := fun s => q.eval s * H s
  have hKd : Differentiable ℂ K := by
    intro a
    by_cases ha : a ∈ E
    · obtain ⟨q₁, hq₁⟩ := hqa a ha
      have hcb : Continuous fun z => (1 + ∑ j ∈ Finset.range (d + 1),
          ‖(Q j).eval z * (Q (d + 1)).eval z ^ (d - j)‖) * ‖q₁.eval z‖ := by fun_prop
      have hKa : K a = 0 := by simp [K, hq₁]
      have hO : (fun s => K s - K a) =O[𝓝 a] fun s => (s - a) ^ 2 := by
        refine Asymptotics.IsBigO.of_bound ((1 + ∑ j ∈ Finset.range (d + 1),
            ‖(Q j).eval a * (Q (d + 1)).eval a ^ (d - j)‖) * ‖q₁.eval a‖ + 1) ?_
        have hEa : ∀ᶠ s in 𝓝 a, s ∉ E \ {a} :=
          (hE.sdiff (t := {a})).isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [hcb.continuousAt.eventually (gt_mem_nhds (lt_add_one _)), hEa] with s h1 h2
        by_cases hsa : s = a
        · subst hsa; simp
        · have hsE : s ∉ E := fun h => h2 ⟨h, hsa⟩
          rw [hKa, sub_zero]
          have h3 : K s = (Q (d + 1)).eval s * H s * q₁.eval s * (s - a) ^ 2 := by
            simp only [K, hq₁, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]; ring
          rw [h3, norm_mul, norm_mul]
          gcongr
          refine le_trans ?_ h1.le
          gcongr
          exact hbound s hsE
      have hder : HasDerivAt K 0 a := by
        rw [hasDerivAt_iff_isLittleO]
        simp only [smul_zero, sub_zero]
        refine hO.trans_isLittleO ?_
        have : (fun s : ℂ => (s - a) ^ 2) =o[𝓝 a] fun s => (s - a) ^ 1 := by
          have h1 : Tendsto (fun s : ℂ => s - a) (𝓝 a) (𝓝 0) := by
            have : ContinuousAt (fun s : ℂ => s - a) a := by fun_prop
            simpa using this.tendsto
          exact (Asymptotics.isLittleO_pow_pow (by norm_num)).comp_tendsto h1
        simpa using this
      exact hder.differentiableAt
    · exact (q.differentiable a).mul (hHd a ha)
  obtain ⟨p, hpQ, hp⟩ := weights_exists_polynomial_part hn hqQ hm
  have hKp : (fun s => K s - p.eval s) = fun _ => 0 := by
    have h1 : Tendsto (fun s => K s - p.eval s) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      refine hp.congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max R R₂)] with s hs
      simp only [K, hHfar s hs]
    funext s
    exact (hKd.sub p.differentiable).apply_eq_of_tendsto_cocompact s h1
  obtain ⟨R₃, hR₃⟩ := (show {s | q.eval s = 0}.Finite by
    simpa using Polynomial.finite_setOfPred_isRoot hq0).isBounded.exists_norm_le
  refine ⟨p, q, hpQ, hqQ, hq0, max (max R R₂) R₃, fun s hs => ?_⟩
  have h1 : q.eval s ≠ 0 := fun h => absurd (hR₃ s h) (not_le.2 ((le_max_right _ _).trans_lt hs))
  refine ⟨h1, ?_⟩
  have h2 := sub_eq_zero.1 (congrFun hKp s)
  rw [← hHfar s ((le_max_left _ _).trans_lt hs), eq_div_iff h1, ← h2]
  simp only [K]; ring

/-- If `M_m ∈ M ℚ̄` for all `m`, `Mℚ̄ ∩ π𝒫 = 0`, all level sets of `f` have mass zero and the
generating function is algebraic, then all moments vanish. -/
theorem weights_mom_eq_zero (hn : Nice f g R) {M : ℂ} (hM : M ≠ 0)
    (hMQ : ∀ a ∈ KZ.Qbar, piP (M * a) → a = 0) (hm : ∀ m, M⁻¹ * mom f g m ∈ KZ.Qbar)
    (hnull : ∀ a, ∫ x in f ⁻¹' {a}, g x = 0)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => M⁻¹ * mom f g m)) :
    ∀ m, mom f g m = 0 := by
  classical
  obtain ⟨n, q, hqQ, hqn, ⟨j₀, hj₀⟩, hrel⟩ := descend hm halg
  -- the relation as an identity of functions
  have hR0 := hn.nonneg
  have hEv : ∀ s : ℂ, R < ‖s‖ → Ev (PowerSeries.mk fun m => M⁻¹ * mom f g m) s⁻¹ (s * (M⁻¹ * Phi volume f g s)) := by
    intro s hs
    have hs0 : s ≠ 0 := norm_pos_iff.1 (hR0.trans_lt hs)
    have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
    constructor
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        ((summable_geometric_of_lt_one (r := R * ‖s‖⁻¹) (by positivity) (by
          rw [← div_eq_mul_inv, div_lt_one hsn]; exact hs)).mul_left (‖M⁻¹‖ * ∫ x, ‖g x‖))
      rw [PowerSeries.coeff_mk, norm_mul, norm_mul, norm_pow, norm_inv s, mul_pow]
      calc _ ≤ ‖M⁻¹‖ * (R ^ m * ∫ x, ‖g x‖) * ‖s‖⁻¹ ^ m := by
            gcongr; exact norm_moment_le hn.meas_f hn.bd hn.int_g m
        _ = _ := by ring
    · have h1 := (hasSum_Phi hn.meas_f hn.bd hn.int_g hs).mul_left (s * M⁻¹)
      rw [mul_assoc] at h1
      refine h1.congr_fun fun m => ?_
      rw [PowerSeries.coeff_mk, pow_succ, mom]; field_simp
  have hfun : ∀ s : ℂ, R < ‖s‖ →
      ∑ j ∈ Finset.range n, (q j).eval s⁻¹ * (s * (M⁻¹ * Phi volume f g s)) ^ j = 0 := by
    intro s hs
    have h1 := Ev.sum (Finset.range n) fun j _ => (Ev.poly (t := s⁻¹) (q j)).mul ((hEv s hs).pow j)
    rw [hrel] at h1
    exact h1.unique Ev.zero
  -- clear denominators
  set D := (Finset.range n).sup fun j => (q j).natDegree with hD
  have hDj : ∀ j, (q j).natDegree ≤ D := by
    intro j
    by_cases h : j < n
    · exact Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_range.2 h)
    · rw [hqn j (by omega)]; simp
  let Q : ℕ → Polynomial ℂ := fun j => ∑ k ∈ Finset.range (D + 1),
    Polynomial.C ((q j).coeff k) * Polynomial.X ^ (D - k + j)
  have hQev : ∀ j, ∀ s : ℂ, s ≠ 0 → (Q j).eval s = s ^ D * s ^ j * (q j).eval s⁻¹ := by
    intro j s hs
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Polynomial.eval_eq_sum_range' (n := D + 1) (Nat.lt_succ_of_le (hDj j)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have : s ^ D = s ^ (D - k) * s ^ k := by rw [← pow_add]; congr 1; omega
    rw [this, pow_add, inv_pow]; field_simp
  have hQQ : ∀ j, QPoly (Q j) := by
    intro j i
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine sum_mem fun k _ => mul_mem (hqQ j k) ?_
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hQ0 : ∀ j, q j ≠ 0 → Q j ≠ 0 := by
    intro j hj h0
    apply hj
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (s := {t : ℂ | t ≠ 0})
      (fun t ht => ?_) (Set.Finite.infinite_compl (Set.finite_singleton (0 : ℂ))))
    have ht : t ≠ 0 := ht
    have h1 := hQev j t⁻¹ (inv_ne_zero ht)
    rw [h0, Polynomial.eval_zero, inv_inv] at h1
    have h2 : (t⁻¹) ^ D * t⁻¹ ^ j ≠ 0 := by positivity
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  -- the degree
  have hex : ∃ J, ∀ j, J ≤ j → q j = 0 := ⟨n, hqn⟩
  set J := Nat.find hex with hJ
  have hJ1 := Nat.find_spec hex
  have hJn : J ≤ n := Nat.find_min' hex hqn
  have hJ0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · exact absurd (hJ1 j₀ (by rw [← hJ, h]; exact Nat.zero_le _)) hj₀
    · exact h
  have hJ2 : q (J - 1) ≠ 0 := by
    intro h0
    have := Nat.find_min' hex (m := J - 1) fun j hj => by
      rcases Nat.lt_or_ge j J with h | h
      · rwa [show j = J - 1 by omega]
      · exact hJ1 j h
    omega
  have hrelJ : ∀ s : ℂ, R < ‖s‖ → ∑ j ∈ Finset.range J, (Q j).eval s * (M⁻¹ * Phi volume f g s) ^ j = 0 := by
    intro s hs
    have hs0 : s ≠ 0 := norm_pos_iff.1 (hR0.trans_lt hs)
    have h1 := hfun s hs
    have h2 : ∑ j ∈ Finset.range n, (q j).eval s⁻¹ * (s * (M⁻¹ * Phi volume f g s)) ^ j =
        ∑ j ∈ Finset.range J, (q j).eval s⁻¹ * (s * (M⁻¹ * Phi volume f g s)) ^ j := by
      refine (Finset.sum_subset (Finset.range_mono hJn) fun j _ hj => ?_).symm
      rw [hJ1 j (not_lt.1 fun h => hj (Finset.mem_range.2 h))]; simp
    rw [h2] at h1
    calc _ = s ^ D * ∑ j ∈ Finset.range J, (q j).eval s⁻¹ * (s * (M⁻¹ * Phi volume f g s)) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hQev j s hs0, mul_pow]; ring
      _ = 0 := by rw [h1, mul_zero]
  have hJ3 : J ≠ 1 := by
    intro h1
    refine hQ0 _ hJ2 (Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono
      (s := {s : ℂ | R < ‖s‖}) (fun s hs => ?_) ?_))
    · have := hrelJ s hs
      rw [h1] at this
      simpa [h1] using this
    · intro hfin
      obtain ⟨C, hC⟩ := hfin.isBounded.exists_norm_le
      have h2 := hC ((max R C + 1 : ℝ) : ℂ) (by
        change R < ‖_‖
        rw [Complex.norm_real]
        exact lt_of_lt_of_le (by linarith [le_max_left R C]) (le_abs_self _))
      rw [Complex.norm_real] at h2
      linarith [le_abs_self (max R C + 1), le_max_right R C, Real.norm_eq_abs (max R C + 1)]
  obtain ⟨d, hd⟩ : ∃ d, J = d + 2 := ⟨J - 2, by omega⟩
  obtain ⟨p, q', hp, hq', hq'0, T, hT⟩ := weights_rational_of_algebraic hn hM hMQ hm (d := d) hQQ
    (by have := hQ0 _ hJ2; rwa [hd] at this) (T₀ := R) (fun s hs => by rw [← hd]; exact hrelJ s hs)
  -- principal parts
  have hpp := fun a (ha : a ∈ KZ.Qbar) => principal_part_qbar hp hq' hq'0 ha
  choose! nn cc hh hc1 hc2 hc3 hc4 using hpp
  have hZ : {s | q'.eval s = 0}.Finite := by simpa using Polynomial.finite_setOfPred_isRoot hq'0
  have hSQ : ∀ a ∈ hZ.toFinset, a ∈ KZ.Qbar := fun a ha => root_mem_qbar hq' hq'0 (by simpa using ha)
  have hprin : ∀ a ∈ KZ.Qbar, ∀ k, cc a k = 0 := by
    intro a ha
    obtain ⟨h1, h2⟩ := principal_parts_at hn hZ (r := fun s => M * (p.eval s / q'.eval s))
      (fun s hs => ((p.differentiable s).div (q'.differentiable s) hs).const_mul M) (fun s hs => by
        rw [← (hT s hs).2, mul_inv_cancel_left₀ hM]) ha (n := nn a) (c := fun k => M * cc a k)
      (h := fun s => M * hh a s) ((hc3 a ha).continuousAt.const_mul M) (by
        filter_upwards [hc4 a ha] with s hs
        rw [hs, mul_add, Finset.mul_sum]
        simp only [mul_assoc]) (fun j hj => by rw [hc2 a ha j hj, mul_zero])
    intro k
    refine hMQ _ (hc1 a ha k) ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rwa [hnull, sub_zero] at h1
    · exact h2 k hk
  have hc5 : ∀ a ∈ KZ.Qbar, ∀ᶠ s in 𝓝[≠] a, p.eval s / q'.eval s = hh a s := by
    intro a ha
    filter_upwards [hc4 a ha] with s hs
    rw [hs, Finset.sum_eq_zero fun k _ => by rw [hprin a ha k, zero_mul], zero_add]
  set S := hZ.toFinset with hS
  let W : ℂ → ℂ := fun s => if s ∈ S then hh s s else p.eval s / q'.eval s
  have hWd : Differentiable ℂ W := by
    intro a
    by_cases ha : a ∈ S
    · have haQ := hSQ a ha
      have h1 : W =ᶠ[𝓝 a] hh a := by
        have h3 : ∀ᶠ s in 𝓝[≠] a, s ∉ S := by
          have h4 : ∀ᶠ s in 𝓝 a, s ∉ (S : Set ℂ) \ {a} :=
            (S.finite_toSet.sdiff (t := {a})).isClosed.isOpen_compl.mem_nhds (by simp)
          filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h5 h6 h7
          exact h5 ⟨h7, h6⟩
        have h2 : ∀ᶠ s in 𝓝[≠] a, W s = hh a s := by
          filter_upwards [hc5 a haQ, h3] with s h5 h6
          simp only [W]
          rw [ite_eq_right h6, h5]
        rw [eventually_nhdsWithin_iff] at h2
        filter_upwards [h2] with s hs
        by_cases hsa : s = a
        · subst hsa; simp only [W]; rw [ite_eq_left ha]
        · exact hs hsa
      exact (hc3 a haQ).differentiableAt.congr_of_eventuallyEq h1
    · have hq'a : q'.eval a ≠ 0 := fun h => ha (by simpa [S] using h)
      have h1 : W =ᶠ[𝓝 a] fun s => p.eval s / q'.eval s := by
        filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds ha] with s hs
        have hs : s ∉ S := hs
        simp only [W]; rw [ite_eq_right hs]
      exact ((p.differentiable a).div (q'.differentiable a) hq'a).congr_of_eventuallyEq h1
  have hfarS : ∀ s, T < ‖s‖ → s ∉ S := fun s hs h => (hT s hs).1 (by simpa [S] using h)
  have hWt : Tendsto W (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have t1 : Tendsto (Phi volume f g) (cobounded ℂ) (𝓝 0) := by
      have hfar : ∀ᶠ s : ℂ in cobounded ℂ, R < ‖s‖ :=
        tendsto_norm_cobounded_atTop.eventually_gt_atTop R
      have h3 : ∀ᶠ s : ℂ in cobounded ℂ, ‖Phi volume f g s‖ ≤ (‖s‖ - R)⁻¹ * ∫ x, ‖g x‖ := by
        filter_upwards [hfar] with s hs
        rw [Phi, ← integral_const_mul]
        refine norm_integral_le_of_norm_le (hn.int_g.norm.const_mul _) (ae_of_all _ fun x => ?_)
        rw [norm_mul, norm_inv]
        have hx := sub_norm_pos hn.bd (s := s) x
        have h0 : 0 < ‖s‖ - R := by linarith
        gcongr
      have h4 : Tendsto (fun s : ℂ => (‖s‖ - R)⁻¹ * ∫ x, ‖g x‖) (cobounded ℂ) (𝓝 0) := by
        have := (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ (-R) (tendsto_norm_cobounded_atTop (E := ℂ)))).mul_const
            (∫ x, ‖g x‖)
        rw [zero_mul] at this
        exact this
      exact squeeze_zero_norm' h3 h4
    have t3 := t1.const_mul M⁻¹
    rw [mul_zero] at t3
    refine t3.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop T] with s hs
    simp only [W]; rw [ite_eq_right (hfarS s hs), (hT s hs).2]
  have hPhi : ∀ s, T < ‖s‖ → Phi volume f g s = 0 := by
    intro s hs
    have h1 := hWd.apply_eq_of_tendsto_cocompact s hWt
    simp only [W] at h1
    rw [ite_eq_right (hfarS s hs), ← (hT s hs).2] at h1
    exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hM)
  intro m
  set r := max (max R T) 0 + 1 with hr
  have hr1 : R < r := by have := (le_max_left R T).trans (le_max_left _ (0 : ℝ)); linarith
  have hr2 : T < r := by have := (le_max_right R T).trans (le_max_left _ (0 : ℝ)); linarith
  have hr4 : 0 < r := by have := le_max_right (max R T) (0 : ℝ); linarith
  have h1 := circle_Phi hn hr1 m
  have h4 : (∮ s in C(0, r), s ^ m * Phi volume f g s) = ∮ s in C(0, r), (0 : ℂ) := by
    refine circleIntegral.integral_congr hr4.le fun s hs => ?_
    have : ‖s‖ = r := by simpa using hs
    rw [hPhi s (by rw [this]; exact hr2), mul_zero]
  rw [h4] at h1
  have h5 : (∮ s in C(0, r), (0 : ℂ)) = 0 := by simp [circleIntegral]
  rw [h5] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left Complex.two_pi_I_ne_zero

/-- `weights_mom_eq_zero` for a semialgebraic pair. -/
theorem weights_moments_eq_zero (P : SemialgPair) {M : ℂ} (hM : M ≠ 0)
    (hMQ : ∀ a ∈ KZ.Qbar, piP (M * a) → a = 0) (hm : ∀ m, M⁻¹ * P.moment m ∈ KZ.Qbar)
    (hnull : ∀ a, P.mass {a} = 0)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => M⁻¹ * P.moment m)) :
    ∀ m, P.moment m = 0 := by
  obtain ⟨K, f, g, R, hn, hmm, hB⟩ := P.exists_nice
  intro m
  rw [← hmm]
  refine weights_mom_eq_zero hn hM hMQ (fun m => by rw [hmm]; exact hm m) (fun a => by
    rw [hB _ (measurableSet_singleton a)]; exact hnull a) ?_ m
  simpa only [hmm] using halg

end SemialgMoments

end
