module

public import SemialgMoments.Jump

/-!
# An algebraic germ with algebraic coefficients is rational (analytic part of Theorem 1.6)
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- A complex polynomial with algebraic coefficients. -/
def QPoly (p : Polynomial ℂ) : Prop := ∀ i, p.coeff i ∈ KZ.Qbar

theorem QPoly.mem_range {p : Polynomial ℂ} (hp : QPoly p) :
    ∃ p₀ : Polynomial KZ.Qbar, p₀.map (algebraMap KZ.Qbar ℂ) = p := by
  have : p ∈ Polynomial.lifts (algebraMap KZ.Qbar ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i; exact ⟨⟨_, hp i⟩, rfl⟩
  exact (Polynomial.mem_lifts _).1 this

theorem qpoly_map (p₀ : Polynomial KZ.Qbar) : QPoly (p₀.map (algebraMap KZ.Qbar ℂ)) := fun i => by
  rw [Polynomial.coeff_map]; exact (p₀.coeff i).2

theorem QPoly.eval_mem {p : Polynomial ℂ} (hp : QPoly p) {a : ℂ} (ha : a ∈ KZ.Qbar) :
    p.eval a ∈ KZ.Qbar := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hp i) (pow_mem ha i)

/-- A root of a non-zero polynomial with algebraic coefficients is algebraic. -/
theorem root_mem_qbar {p : Polynomial ℂ} (hp : QPoly p) (hp0 : p ≠ 0) {y : ℂ}
    (hy : p.eval y = 0) : y ∈ KZ.Qbar := by
  obtain ⟨p₀, rfl⟩ := hp.mem_range
  have h1 : IsAlgebraic KZ.Qbar y := ⟨p₀, fun h => hp0 (by rw [h, Polynomial.map_zero]), by
    rwa [Polynomial.eval_map_algebraMap] at hy⟩
  have h2 : Algebra.IsAlgebraic ℚ KZ.Qbar := inferInstance
  exact mem_algebraicClosure_iff.mpr (h1.restrictScalars ℚ)

theorem isPreconnected_exterior (T : ℝ) : IsPreconnected {s : ℂ | T < ‖s‖} := by
  rcases lt_or_ge T 0 with hT | hT
  · have : {s : ℂ | T < ‖s‖} = univ := eq_univ_of_forall fun s => hT.trans_le (norm_nonneg _)
    rw [this]; exact isPreconnected_univ
  · have : {s : ℂ | T < ‖s‖} = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        (Ioi T ×ˢ univ) := by
      ext s; constructor
      · intro hs; exact ⟨(‖s‖, Complex.arg s), ⟨hs, trivial⟩, Complex.norm_mul_exp_arg_mul_I s⟩
      · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
        have hr : T < r := hr
        simp only [mem_ofPred_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hT.trans hr.le)]
        exact hr
    rw [this]
    exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

/-- Root bound: if `y^(d+1) = -Σ_{j ≤ d} b_j y^j` then `|y| ≤ 1 + Σ |b_j|`. -/
theorem root_bound {d : ℕ} {b : ℕ → ℂ} {y : ℂ}
    (h : y ^ (d + 1) + ∑ j ∈ Finset.range (d + 1), b j * y ^ j = 0) :
    ‖y‖ ≤ 1 + ∑ j ∈ Finset.range (d + 1), ‖b j‖ := by
  have hB : 0 ≤ ∑ j ∈ Finset.range (d + 1), ‖b j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · linarith
  · have h2 : ‖y‖ ^ (d + 1) ≤ (∑ j ∈ Finset.range (d + 1), ‖b j‖) * ‖y‖ ^ d := by
      rw [← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul, norm_pow]
      gcongr
      · exact h1.le
      · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h3 : 0 < ‖y‖ ^ d := by positivity
    rw [pow_succ'] at h2
    linarith [le_of_mul_le_mul_right h2 h3]

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-- `q Φ - p` tends to `0` at infinity, with `p` the polynomial part. -/
theorem exists_polynomial_part (hn : Nice f g R) {q : Polynomial ℂ} (hq : QPoly q)
    (hm : ∀ m, mom f g m ∈ KZ.Qbar) : ∃ p : Polynomial ℂ, QPoly p ∧
      Tendsto (fun s => q.eval s * Phi volume f g s - p.eval s) (cobounded ℂ) (𝓝 0) := by
  let p : Polynomial ℂ := ∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff j) *
    ∑ i ∈ Finset.range j, Polynomial.C (mom f g i) * Polynomial.X ^ (j - 1 - i)
  refine ⟨p, fun i => ?_, ?_⟩
  · simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine sum_mem fun j _ => mul_mem (hq j) (sum_mem fun i _ => mul_mem (hm i) ?_)
    rw [Polynomial.coeff_X_pow]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  · have hfar : ∀ᶠ s : ℂ in cobounded ℂ, R < ‖s‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop R
    have h1 : (fun s => q.eval s * Phi volume f g s - p.eval s) =ᶠ[cobounded ℂ]
        fun s => ∑ j ∈ Finset.range (q.natDegree + 1),
          q.coeff j * Phi volume f (fun x => f x ^ j * g x) s := by
      filter_upwards [hfar] with s hs
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Phi_pow_mul hn _ hs, mul_sub, Finset.sum_sub_distrib]
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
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
    simpa using (squeeze_zero_norm' h3 h4).const_mul (q.coeff j)

/-- **An algebraic germ with algebraic moments is rational.** -/
theorem rational_of_algebraic (hn : Nice f g R) (hm : ∀ m, mom f g m ∈ KZ.Qbar) {d : ℕ}
    {Q : ℕ → Polynomial ℂ} (hQ : ∀ j, QPoly (Q j)) (hQd : Q (d + 1) ≠ 0) {T₀ : ℝ}
    (hrel : ∀ s, T₀ < ‖s‖ → ∑ j ∈ Finset.range (d + 2), (Q j).eval s * Phi volume f g s ^ j = 0) :
    ∃ p q : Polynomial ℂ, QPoly p ∧ QPoly q ∧ q ≠ 0 ∧ ∃ T : ℝ, ∀ s, T < ‖s‖ →
      q.eval s ≠ 0 ∧ Phi volume f g s = p.eval s / q.eval s := by
  classical
  obtain ⟨E, hE, hEQ, hloc⟩ := exists_isCont hn
  -- the relation persists
  have hper : ∀ V e, IsCont f g V e → ∀ s ∈ V,
      ∑ j ∈ Finset.range (d + 2), (Q j).eval s * e s ^ j = 0 := by
    intro V e h
    obtain ⟨z₀, hz₀, hzT, hev⟩ := h.far T₀
    refine ((show DifferentiableOn ℂ (fun s => ∑ j ∈ Finset.range (d + 2),
      (Q j).eval s * e s ^ j) V from DifferentiableOn.fun_sum fun j _ =>
        (Q j).differentiable.differentiableOn.mul (h.diff.pow j)).analyticOnNhd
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
    have halg : ∀ V e, IsCont f g V e → ∀ s ∈ V, s ∈ KZ.Qbar → s ∉ Z → e s ∈ KZ.Qbar := by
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
      exact sub_eq_zero.1 (eq_zero_of_piP
        (sub_mem (halg V e h s h1 h3 h4) (halg V' e' h' s h2 h3 h4)) (jump hn h h' h3 h1 h2))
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
  let H : ℂ → ℂ := fun z => e z z
  have hHloc : ∀ z ∉ E, ∀ V' e', IsCont f g V' e' → z ∈ V' → H =ᶠ[𝓝 z] e' := by
    intro z hz V' e' h' hz'
    filter_upwards [h'.op.mem_nhds hz', hE.isClosed.isOpen_compl.mem_nhds hz] with w hw hwE
    exact hagree _ _ _ _ (hcont w hwE) h' ⟨hzV w hwE, hw⟩
  have hHd : ∀ z ∉ E, DifferentiableAt ℂ H z := fun z hz =>
    ((hcont z hz).diff.differentiableAt ((hcont z hz).op.mem_nhds (hzV z hz))).congr_of_eventuallyEq
      (hHloc z hz _ _ (hcont z hz) (hzV z hz))
  have hHrel : ∀ z ∉ E, ∑ j ∈ Finset.range (d + 2), (Q j).eval z * H z ^ j = 0 := fun z hz =>
    hper _ _ (hcont z hz) z (hzV z hz)
  obtain ⟨R₂, hR₂⟩ := hE.isBounded.exists_norm_le
  have hHfar : ∀ s, max R R₂ < ‖s‖ → H s = Phi volume f g s := by
    have hne : (Eᶜ : Set ℂ).Nonempty := hE.infinite_compl.nonempty
    obtain ⟨z, hz⟩ := hne
    obtain ⟨z₀, hz₀, hzT, hev⟩ := (hcont z hz).far (max R R₂)
    have hz₀E : z₀ ∉ E := fun h => absurd (hR₂ z₀ h) (not_le.2 ((le_max_right _ _).trans_lt hzT))
    have hop : IsOpen {s : ℂ | max R R₂ < ‖s‖} := isOpen_lt continuous_const continuous_norm
    exact ((show DifferentiableOn ℂ H {s : ℂ | max R R₂ < ‖s‖} from fun s hs =>
        (hHd s fun h => absurd (hR₂ s h)
          (not_le.2 ((le_max_right _ _).trans_lt hs))).differentiableWithinAt).analyticOnNhd
      hop).eqOn_of_preconnected_of_eventuallyEq
      ((show DifferentiableOn ℂ (Phi volume f g) {s : ℂ | max R R₂ < ‖s‖} from fun s hs =>
        (differentiableAt_Phi hn.meas_f hn.bd hn.int_g
          ((le_max_left _ _).trans_lt hs)).differentiableWithinAt).analyticOnNhd hop)
      (isPreconnected_exterior _) hzT ((hHloc z₀ hz₀E _ _ (hcont z hz) hz₀).trans hev)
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
  obtain ⟨p, hpQ, hp⟩ := exists_polynomial_part hn hqQ hm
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

end SemialgMoments

end
