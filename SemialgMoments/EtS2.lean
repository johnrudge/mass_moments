module

public import SemialgMoments.EtS2Step

/-!
# S2 on `Y`: the push (paper, Proposition 4.5)

`etPush : EtPush`. The map `P` is a concatenation of `K` steps `Z ↦ σ(Z + θ h Λw(Z))`
(`exists_step`); in the coordinate `mob c (U)` each step is `s ↦ (1 - h χ(s)) s` up to a small
error, so the planar lemma `S2.planar` applies.
-/

open MvPolynomial Filter Topology Set Metric
open OAI.NumberTheory.Transcendence Problem26 Problem26.Thimble Problem26.Thimble.S2

@[expose] public section
noncomputable section

namespace SemialgMoments.EtS2

variable {n N : ℕ} {S : EtData n N} {U : MvPolynomial (Fin N) ℂ}

theorem D_nonneg (Z : Fin N → ℂ) : 0 ≤ S.D U Z := by
  unfold EtData.D
  exact Real.sSup_nonneg (by rintro _ ⟨w, -, -, rfl⟩; exact norm_nonneg _)

theorem continuousAt_mob {c s : ℂ} (h : 1 - c * s ≠ 0) : ContinuousAt (mob c) s := by
  unfold mob
  exact continuousAt_id.div (by fun_prop) h

theorem norm_le_mob {c s : ℂ} (h : ‖c‖ * ‖s‖ ≤ 3 / 4) : ‖s‖ ≤ 2 * ‖mob c s‖ := by
  have h1 := one_sub_ne h
  have h2 : s = mob c s * (1 - c * s) := (div_mul_cancel₀ _ h1).symm
  have h3 : ‖1 - c * s‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]; linarith
  calc ‖s‖ = ‖mob c s‖ * ‖1 - c * s‖ := by rw [← norm_mul, ← h2]
    _ ≤ ‖mob c s‖ * 2 := by gcongr
    _ = _ := by ring

theorem half_le {c s : ℂ} (h : ‖c‖ * ‖s‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 - c * s‖ := by
  have := norm_sub_norm_le (1 : ℂ) (c * s)
  rw [norm_one, norm_mul] at this; linarith

theorem mob_le {c s : ℂ} (h : ‖c‖ * ‖s‖ ≤ 1 / 2) : ‖mob c s‖ ≤ 2 * ‖s‖ := by
  have := half_le h
  unfold mob
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg s]

/-- `D` is bounded below over compact sets that miss `KD`. -/
theorem lower {c : ℂ} {A : Set ℂ} (hA : IsCompact A) (hAK : ∀ s, mob c s ∈ A → s ∉ S.KD U) :
    ∃ c₀ R' : ℝ, 0 < c₀ ∧ 0 ≤ R' ∧ ∀ Z ∈ S.Y, ‖c‖ * ‖ev U Z‖ ≤ 3 / 4 → mob c (ev U Z) ∈ A →
      c₀ ≤ S.D U Z ∧ ‖ev U Z‖ ≤ R' := by
  obtain ⟨R, hR⟩ := hA.isBounded.exists_norm_le
  have hb : ∀ Z : Fin N → ℂ, ‖c‖ * ‖ev U Z‖ ≤ 3 / 4 → mob c (ev U Z) ∈ A →
      ‖ev U Z‖ ≤ 2 * |R| := fun Z h1 h2 =>
    (norm_le_mob h1).trans (by have := (hR _ h2).trans (le_abs_self R); linarith)
  suffices h : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ Z ∈ S.Y, ‖c‖ * ‖ev U Z‖ ≤ 3 / 4 → mob c (ev U Z) ∈ A →
      c₀ ≤ S.D U Z by
    obtain ⟨c₀, h0, h⟩ := h
    exact ⟨c₀, 2 * |R|, h0, by positivity, fun Z h1 h2 h3 => ⟨h Z h1 h2 h3, hb Z h2 h3⟩⟩
  by_contra hcon
  push Not at hcon
  choose Z hZY hZc hZA hZD using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨s, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : ℂ) (2 * |R|)).tendsto_subseq
    (x := fun k => ev U (Z k)) fun k => by
      rw [mem_closedBall, dist_zero_right]; exact hb _ (hZc k) (hZA k)
  have hs : ‖c‖ * ‖s‖ ≤ 3 / 4 :=
    le_of_tendsto (tendsto_const_nhds.mul hlim.norm) (Eventually.of_forall fun k => hZc _)
  have hmA : mob c s ∈ A :=
    hA.isClosed.mem_of_tendsto ((continuousAt_mob (one_sub_ne hs)).tendsto.comp hlim)
      (Eventually.of_forall fun k => hZA _)
  refine hAK s hmA ⟨Z ∘ ψ, fun k => hZY _, ?_, hlim⟩
  exact squeeze_zero (fun k => D_nonneg _) (fun k => (hZD (ψ k)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)

theorem mob_alg {u x τ D E v : ℂ} (hD : D ≠ 0) (hE : E ≠ 0) (h1 : D = 1 - x)
    (h2 : E = 1 + τ * x) (h3 : v = u - τ * (u * D)) :
    v / (D * E) - (1 - τ) * (u / D) = u / D * (τ ^ 2 * x) / E := by
  field_simp
  rw [h3, h2, h1]; ring

/-- The exact radial step in the coordinate `mob c`. -/
theorem mob_step {c u u' : ℂ} {τ e : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hu : ‖c‖ * ‖u‖ ≤ 1 / 2) (hu' : ‖c‖ * ‖u'‖ ≤ 1 / 2)
    (h : ‖u' - (u - (τ : ℂ) * (u * (1 - c * u)))‖ ≤ e) :
    ‖mob c u' - ((1 - τ : ℝ) : ℂ) * mob c u‖ ≤ 4 * e + 2 * ‖u‖ * τ ^ 2 := by
  set v := u - (τ : ℂ) * (u * (1 - c * u)) with hv
  have hcu : ‖c * u‖ ≤ 1 / 2 := by rw [norm_mul]; exact hu
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ0]
  have hvn : ‖v‖ ≤ ‖u‖ := by
    have e1 : v = u * (((1 - τ : ℝ) : ℂ) + (τ : ℂ) * (c * u)) := by rw [hv]; push_cast; ring
    have e2 : ‖((1 - τ : ℝ) : ℂ) + (τ : ℂ) * (c * u)‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hτn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      nlinarith
    rw [e1, norm_mul]
    nlinarith [norm_nonneg u]
  have hcv : ‖c‖ * ‖v‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hvn (norm_nonneg _)).trans hu
  have n1 := half_le hu
  have n2 := half_le hu'
  have n3 := half_le hcv
  have z1 : 1 - c * u ≠ 0 := norm_pos_iff.1 (by linarith)
  have z2 : 1 - c * u' ≠ 0 := norm_pos_iff.1 (by linarith)
  have z3 : 1 - c * v ≠ 0 := norm_pos_iff.1 (by linarith)
  have n4 : 1 / 2 ≤ ‖1 + (τ : ℂ) * (c * u)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-((τ : ℂ) * (c * u)))
    rw [norm_one, norm_neg, norm_mul, hτn, sub_neg_eq_add] at h1
    nlinarith [norm_nonneg (c * u)]
  have z4 : 1 + (τ : ℂ) * (c * u) ≠ 0 := norm_pos_iff.1 (by linarith)
  have hfac : 1 - c * v = (1 - c * u) * (1 + (τ : ℂ) * (c * u)) := by rw [hv]; ring
  have e1 : mob c u' - mob c v = (u' - v) / ((1 - c * u') * (1 - c * v)) := by
    unfold mob; rw [div_sub_div _ _ z2 z3]; congr 1; ring
  have e2 : mob c v - ((1 - τ : ℝ) : ℂ) * mob c u =
      mob c u * ((τ : ℂ) ^ 2 * (c * u)) / (1 + (τ : ℂ) * (c * u)) := by
    unfold mob
    rw [hfac]
    push_cast
    exact mob_alg z1 z4 rfl rfl hv
  have b1 : ‖mob c u' - mob c v‖ ≤ 4 * e := by
    rw [e1, norm_div, norm_mul, div_le_iff₀ (by positivity)]
    have : 1 / 4 ≤ ‖1 - c * u'‖ * ‖1 - c * v‖ := by nlinarith
    have he : 0 ≤ e := (norm_nonneg _).trans h
    nlinarith
  have b2 : ‖mob c v - ((1 - τ : ℝ) : ℂ) * mob c u‖ ≤ 2 * ‖u‖ * τ ^ 2 := by
    rw [e2, norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul, norm_pow, hτn]
    have h1 := mob_le hu
    have h2 : τ ^ 2 * ‖c * u‖ ≤ τ ^ 2 * (1 / 2) := by gcongr
    calc _ ≤ 2 * ‖u‖ * (τ ^ 2 * (1 / 2)) := by gcongr
      _ = 2 * ‖u‖ * τ ^ 2 * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  calc _ = ‖(mob c u' - mob c v) + (mob c v - ((1 - τ : ℝ) : ℂ) * mob c u)‖ := by
        congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add b1 b2)

/-- The clamp to `[0,1]`. -/
def cl (y : ℝ) : ℝ := max 0 (min 1 y)

theorem cl_mem (y : ℝ) : cl y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The concatenation of `k` steps. -/
def conc {X Z : Type*} (q : X → Z) (stp : ℝ × Z → Z) (K : ℕ) : ℕ → ℝ × X → Z
  | 0 => fun p => q p.2
  | k + 1 => fun p => stp (cl ((K : ℝ) * p.1 - (k : ℝ)), conc q stp K k p)

theorem sa_conc {X Z : Type*} [Geo.SACoord X] [Geo.SACoord Z] {q : X → Z} {stp : ℝ × Z → Z}
    (hq : Geo.SA ∅ q) (hs : Geo.SA ∅ stp) (K k : ℕ) : Geo.SA ∅ (conc q stp K k) := by
  induction k with
  | zero => unfold conc; sadef
  | succ k ih =>
    have h1 : Geo.SA ∅ (fun p : ℝ × X => cl ((K : ℝ) * p.1 - (k : ℝ))) := by unfold cl; sadef
    unfold conc
    exact Geo.SA.comp (g := stp) hs (h1.prod_mk ih)

set_option maxHeartbeats 1600000 in
/-- **S2 on `Y`** (paper, Proposition 4.5). -/
theorem etPush : EtPush := by
  intro p c hc hcq α₁ γ₁ γ₂ α₂ h1 h2 h3 h4 h5 hKD δ' hδ'
  obtain ⟨n, N, S, q, saq, cq, qm, qc, U, B, hU, hB⟩ := p
  dsimp only at *
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = δ' / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; positivity
  -- the arc `A` and the cone
  obtain ⟨A, hAdef⟩ : ∃ A : Set ℂ, A = (fun θ : ℝ => Complex.exp (θ * Complex.I)) '' Icc γ₁ γ₂ :=
    ⟨_, rfl⟩
  have hAc : IsCompact A := by rw [hAdef]; exact isCompact_Icc.image (by fun_prop)
  have hO : IsOpen (openCone α₁ α₂) := isOpen_openCone' h5
  have hAO : A ⊆ openCone α₁ α₂ := by
    rw [hAdef]
    rintro _ ⟨θ, ⟨ha, hb⟩, rfl⟩
    have hθ : θ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩ <;> rw [arg_exp_I hθ] <;> linarith
  obtain ⟨t, ht0, ht1, ht2⟩ := exists_cover hAc hO hAO
  obtain ⟨η, hη, hηA⟩ := hAc.exists_thickening_subset_open
    (isOpen_biUnion fun q _ => isOpen_ball) ht2
  obtain ⟨δ₀, hδ₀0, hδ₀δ⟩ := exists_rat_btwn hδ
  have hδ₀ : (0 : ℝ) < δ₀ := by exact_mod_cast hδ₀0
  -- bounds on the cube
  have hQc : IsCompact (cube n) := isCompact_Icc
  obtain ⟨Rz, hRz⟩ := hQc.exists_bound_of_continuousOn cq
  obtain ⟨Ru, hRu⟩ := hQc.exists_bound_of_continuousOn (continuous_ev (U := U) |>.comp_continuousOn cq)
  have hRu' : ∀ x ∈ cube n, ‖ev U (q x)‖ ≤ |Ru| := fun x hx => (hRu x hx).trans (le_abs_self _)
  have hRz' : ∀ x ∈ cube n, ‖q x‖ ≤ |Rz| := fun x hx => (hRz x hx).trans (le_abs_self _)
  have hcq' : ∀ x ∈ cube n, ‖c‖ * ‖ev U (q x)‖ ≤ 1 / 2 := fun x hx => by
    have := hcq x hx; nlinarith [norm_nonneg c]
  obtain ⟨R, hR⟩ := exists_rat_gt (2 * |Ru|)
  have hR0 : (0 : ℝ) ≤ R := (by positivity : (0 : ℝ) ≤ 2 * |Ru|).trans hR.le
  -- the compact set `A_out`
  set Aout : Set ℂ := {s | (δ₀ : ℝ) / 4 ≤ ‖s‖ ∧ ‖s‖ ≤ R + 2 ∧
    ∃ q ∈ t, ‖unitc δ₀ s - cpt q‖ ≤ rad q} with hAoutdef
  have hu : Continuous (unitc (δ₀ : ℝ)) := by
    unfold unitc
    refine continuous_id.div (Complex.continuous_ofReal.comp
      (continuous_norm.max continuous_const)) fun s => ?_
    have : 0 < max ‖s‖ ((δ₀ : ℝ) / 4) := lt_max_of_lt_right (by linarith)
    exact_mod_cast this.ne'
  have hAoutc : IsCompact Aout := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_norm continuous_const).inter ?_)
      have hcl : IsClosed (⋃ q ∈ t, {s : ℂ | ‖unitc δ₀ s - cpt q‖ ≤ rad q}) :=
        isClosed_biUnion_finset fun q _ =>
          isClosed_le (hu.sub continuous_const).norm continuous_const
      have heq : (⋃ q ∈ t, {s : ℂ | ‖unitc δ₀ s - cpt q‖ ≤ rad q}) =
          {s : ℂ | ∃ q ∈ t, ‖unitc δ₀ s - cpt q‖ ≤ rad q} := by ext s; simp
      rw [heq] at hcl
      exact hcl
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R + 2)).subset fun s hs => ?_
      rw [mem_closedBall, dist_zero_right]; exact hs.2.1
  have hAoutC : Aout ⊆ closedCone α₁ α₂ := by
    rintro s ⟨hs1, -, q, hq, hsq⟩
    have hs0 : s ≠ 0 := by
      intro h; rw [h, norm_zero] at hs1; linarith
    rw [unitc_eq hs1] at hsq
    have hmem : s / (‖s‖ : ℂ) ∈ openCone α₁ α₂ :=
      ht1 q hq (by rw [mem_closedBall, dist_eq_norm]; exact hsq)
    obtain ⟨-, ha, hb⟩ := hmem
    rw [arg_div_norm] at ha hb
    exact ⟨hs0, ha.le, hb.le⟩
  obtain ⟨c₀, R', hc₀, hR', hlow⟩ := lower (S := S) (U := U) (c := c) hAoutc
    fun s hs => hKD s (hAoutC hs)
  obtain ⟨χ, hχdef⟩ : ∃ χ, χ = chi t (δ₀ : ℝ) (R : ℝ) := ⟨_, rfl⟩
  have hχ0 : ∀ s, 0 ≤ χ s := by rw [hχdef]; exact chi_nonneg _ _ _
  have hχ1 : ∀ s, χ s ≤ 1 := by rw [hχdef]; exact chi_le_one _ _ _
  obtain ⟨C₂, hC₂, hstep⟩ := exists_step (S := S) (U := U) hU hc
    (by rw [hχdef]; exact continuous_chi t hδ₀ R) hχ0 hχ1 (by rw [hχdef]; exact sa_chi t δ₀ R)
    hAoutc.isClosed (fun s hs => by
      have hpos : 0 < chi t (δ₀ : ℝ) R s := by
        rw [← hχdef]; exact lt_of_le_of_ne (hχ0 s) (Ne.symm hs)
      obtain ⟨hr1, hr2, q, hq, hqs⟩ := chi_pos hδ₀ ht0 hpos
      exact ⟨hr1.le, hr2.le, q, hq, hqs.le⟩) hc₀ hR' hlow
  -- number of time units `m`
  obtain ⟨m, hm⟩ := exists_nat_gt ((R : ℝ) / δ₀)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmpos : 0 < m := by
    have : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    exact_mod_cast this
  have hmexp : (R : ℝ) * Real.exp (-(m : ℝ)) < δ₀ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (m : ℝ)
    rw [div_lt_iff₀ hδ₀] at hm
    nlinarith
  obtain ⟨rB, hrB⟩ : ∃ rB, rB = Real.exp (C₂ * m) * (1 + |Rz|) := ⟨_, rfl⟩
  obtain ⟨εtot, hεtot⟩ : ∃ e : ℝ, e = min ((δ : ℝ) - δ₀) (min 1 (η * δ₀ / 4)) := ⟨_, rfl⟩
  have hεtot0 : 0 < εtot := by
    rw [hεtot]
    exact lt_min (by linarith) (lt_min one_pos (by have := mul_pos hη hδ₀; linarith))
  have hε1 : εtot ≤ (δ : ℝ) - δ₀ := hεtot ▸ min_le_left _ _
  have hε2 : εtot ≤ 1 := hεtot ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : εtot ≤ η * δ₀ / 4 := hεtot ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = εtot / (8 * (m + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεd]; positivity
  have hεm : ε * (8 * (m + 1)) = εtot := by rw [hεd]; field_simp
  obtain ⟨h₀, hh₀, hstep⟩ := hstep rB ε hε0
  set B₁ : ℝ := εtot / (4 * (|Ru| + 1) * (m + 1)) with hB₁
  have hB₁0 : 0 < B₁ := by positivity
  obtain ⟨Nn, hN⟩ := exists_nat_gt (max 2 (1 / min h₀ B₁))
  have hN2 : (2 : ℝ) < Nn := lt_of_le_of_lt (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < Nn := by linarith
  obtain ⟨hq, hhq⟩ : ∃ hq : ℚ, hq = 1 / (Nn : ℚ) := ⟨_, rfl⟩
  have hh : ((hq : ℚ) : ℝ) = 1 / Nn := by rw [hhq]; push_cast; ring
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = ((hq : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← hhdef] at hh
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh1 : h < 1 := by rw [hh, div_lt_one hNpos]; linarith
  have hhN : h * Nn = 1 := by rw [hh]; field_simp
  have hhm : h < min h₀ B₁ := by
    have h1 : 1 / min h₀ B₁ < Nn := lt_of_le_of_lt (le_max_right _ _) hN
    rw [div_lt_iff₀ (lt_min hh₀ hB₁0)] at h1
    rw [hh, div_lt_iff₀ hNpos]; linarith
  obtain ⟨stp, sas, cs, s0, hs⟩ := hstep hq (by rw [← hhdef]; exact hh0)
    (by rw [← hhdef]; exact hhm.trans_le (min_le_left _ _))
  rw [← hhdef] at hs
  have hhB : h * (4 * (|Ru| + 1) * (m + 1)) ≤ εtot := by
    have := (hhm.trans_le (min_le_right _ _)).le
    rwa [hB₁, le_div_iff₀ (by positivity)] at this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = m * Nn := ⟨_, rfl⟩
  have hhK : h * K = m := by rw [hK]; push_cast; rw [mul_comm (m : ℝ), ← mul_assoc, hhN, one_mul]
  have hKle : ∀ k ≤ K, h * k ≤ m := fun k hk => by
    rw [← hhK]; have : (k : ℝ) ≤ K := by exact_mod_cast hk
    gcongr
  have hgrow : ∀ k ≤ K, (1 + h * C₂) ^ k * (1 + |Rz|) ≤ rB := by
    intro k hk
    rw [hrB]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (1 + h * C₂) ^ k ≤ (Real.exp (h * C₂)) ^ k := by
          refine pow_le_pow_left₀ (by positivity) ?_ k
          have := Real.add_one_le_exp (h * C₂); linarith
      _ = Real.exp ((h * k) * C₂) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          rw [mul_comm C₂]
          exact mul_le_mul_of_nonneg_right (hKle k hk) hC₂
  -- the orbit
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = conc q stp K := ⟨_, rfl⟩
  have hQ0 : ∀ p, Q 0 p = q p.2 := fun p => by rw [hQd]; rfl
  have hQs : ∀ k p, Q (k + 1) p = stp (cl ((K : ℝ) * p.1 - k), Q k p) := fun k p => by
    rw [hQd]; rfl
  have inv : ∀ k ≤ K, ∀ τ : ℝ, ∀ x ∈ cube n, Q k (τ, x) ∈ S.Y ∧
      (∀ j, (x j = 0 ∨ x j = 1) → Q k (τ, x) (S.c j) = (x j : ℂ)) ∧
      1 + ‖Q k (τ, x)‖ ≤ (1 + h * C₂) ^ k * (1 + |Rz|) ∧
      ‖ev U (Q k (τ, x))‖ ≤ ‖ev U (q x)‖ + k * (ε * h) ∧ Q k (τ, x) ∈ Mset S U c rB ∧
      ‖c‖ * ‖ev U (Q k (τ, x))‖ ≤ 1 / 2 := by
    intro k hk τ x hx
    have fin : ∀ Z : Fin N → ℂ, Z ∈ S.Y → 1 + ‖Z‖ ≤ (1 + h * C₂) ^ k * (1 + |Rz|) →
        ‖ev U Z‖ ≤ ‖ev U (q x)‖ + k * (ε * h) →
        Z ∈ Mset S U c rB ∧ ‖c‖ * ‖ev U Z‖ ≤ 1 / 2 := by
      intro Z hZ h6 h7
      have h8 : k * (ε * h) ≤ 1 := by
        have := hKle k hk
        calc k * (ε * h) = ε * (h * k) := by ring
          _ ≤ ε * m := by gcongr
          _ ≤ 1 := by nlinarith
      have h9 : ‖c‖ * ‖ev U Z‖ ≤ 1 / 2 := by
        refine le_trans ?_ (hcq x hx)
        gcongr; linarith
      refine ⟨⟨hZ, ?_, by linarith⟩, h9⟩
      have := h6.trans (hgrow k hk); linarith
    induction k with
    | zero =>
      rw [hQ0]
      have a3 : 1 + ‖q x‖ ≤ (1 + h * C₂) ^ 0 * (1 + |Rz|) := by
        rw [pow_zero, one_mul]; linarith [hRz' x hx]
      have a4 : ‖ev U (q x)‖ ≤ ‖ev U (q x)‖ + (0 : ℕ) * (ε * h) := by simp
      exact ⟨qm x hx, fun j _ => qc x hx j, a3, a4, fin _ (qm x hx) a3 a4⟩
    | succ k ih =>
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ih (by omega) (fun Z hZ h6 h7 => by
        have h8 : k * (ε * h) ≤ 1 := by
          have := hKle k (by omega)
          calc k * (ε * h) = ε * (h * k) := by ring
            _ ≤ ε * m := by gcongr
            _ ≤ 1 := by nlinarith
        have h9 : ‖c‖ * ‖ev U Z‖ ≤ 1 / 2 := by
          refine le_trans ?_ (hcq x hx)
          gcongr; linarith
        refine ⟨⟨hZ, ?_, by linarith⟩, h9⟩
        have := h6.trans (hgrow k (by omega)); linarith)
      rw [hQs]
      obtain ⟨d1, d2, d3, d4⟩ := hs _ (cl_mem ((K : ℝ) * τ - k)) _ b5
      have a3 := d3.trans (mul_le_mul_of_nonneg_left b3
        (by positivity : (0 : ℝ) ≤ 1 + h * C₂))
      rw [← mul_assoc, ← pow_succ'] at a3
      have a4 : ‖ev U (stp (cl ((K : ℝ) * τ - k), Q k (τ, x)))‖ ≤
          ‖ev U (q x)‖ + ((k + 1 : ℕ) : ℝ) * (ε * h) := by
        set u := ev U (Q k (τ, x))
        set T : ℝ := cl ((K : ℝ) * τ - k) * h * χ (mob c u) with hT
        have hT0 : 0 ≤ T := mul_nonneg (mul_nonneg (cl_mem _).1 hh0.le) (hχ0 _)
        have hT1 : T ≤ 1 := by
          have e1 := (cl_mem ((K : ℝ) * τ - k)).2
          have e2 := hχ1 (mob c u)
          have e3 := (cl_mem ((K : ℝ) * τ - k)).1
          calc T ≤ 1 * 1 * 1 := by rw [hT]; gcongr; exact hχ0 _
            _ = 1 := by norm_num
        have hv : ‖u - (T : ℂ) * (u * (1 - c * u))‖ ≤ ‖u‖ := by
          have e1 : u - (T : ℂ) * (u * (1 - c * u)) =
            u * (((1 - T : ℝ) : ℂ) + (T : ℂ) * (c * u)) := by push_cast; ring
          have e2 : ‖((1 - T : ℝ) : ℂ) + (T : ℂ) * (c * u)‖ ≤ 1 := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg hT0, abs_of_nonneg (by linarith)]
            nlinarith
          rw [e1, norm_mul]
          nlinarith [norm_nonneg u]
        have := norm_le_insert' (ev U (stp (cl ((K : ℝ) * τ - k), Q k (τ, x))))
          (u - (T : ℂ) * (u * (1 - c * u)))
        push_cast
        linarith
      refine ⟨d1, fun j hj => ?_, a3, a4, fin _ d1 a3 a4⟩
      rw [d2 j (by rw [b2 j hj]; rcases hj with h' | h' <;> simp [h']), b2 j hj]
  have hQc' : ∀ k ≤ K, ContinuousOn (Q k) (Icc 0 1 ×ˢ cube n) := by
    intro k hk
    induction k with
    | zero =>
      have : Q 0 = fun p => q p.2 := funext hQ0
      rw [this]
      exact cq.comp continuous_snd.continuousOn fun p hp => hp.2
    | succ k ih =>
      have : Q (k + 1) = fun p => stp (cl ((K : ℝ) * p.1 - k), Q k p) := funext (hQs k)
      rw [this]
      refine cs.comp (ContinuousOn.prodMk ?_ (ih (by omega))) fun p hp =>
        ⟨cl_mem _, (inv k (by omega) p.1 p.2 hp.2).2.2.2.2.1⟩
      unfold cl
      exact Continuous.continuousOn (by fun_prop)
  refine ⟨Q K, by rw [hQd]; exact sa_conc saq sas K K, hQc' K le_rfl,
    fun τ _ x hx => (inv K le_rfl τ x hx).1, ?_, fun τ _ x hx => (inv K le_rfl τ x hx).2.1,
    fun τ _ x hx => (inv K le_rfl τ x hx).2.2.2.2.2.trans (by norm_num), ?_⟩
  · intro x hx
    have : ∀ k ≤ K, Q k (0, x) = q x := by
      intro k hk
      induction k with
      | zero => rw [hQ0]
      | succ k ih =>
        have e : cl ((K : ℝ) * 0 - k) = 0 := by
          unfold cl
          refine max_eq_left ((min_le_right _ _).trans ?_)
          rw [mul_zero, zero_sub]; exact neg_nonpos.2 (Nat.cast_nonneg _)
        rw [hQs, ih (by omega)]
        simp only [e]
        exact s0 _ (qm x hx)
    exact this K le_rfl
  · intro x hx hcone
    have fl := (inv K le_rfl 1 x hx).2.2.2.2.2
    by_contra hge
    push Not at hge
    have hge' : δ ≤ ‖mob c (ev U (Q K (1, x)))‖ := by
      have := norm_le_mob (fl.trans (by norm_num)); linarith
    obtain ⟨z, hz⟩ : ∃ z : ℕ → (Fin N → ℂ), z = fun k => Q k (1, x) := ⟨_, rfl⟩
    have hzk : ∀ k, z k = Q k (1, x) := fun k => by rw [hz]
    rw [← hzk] at hge' hcone
    set Eerr : ℝ := 4 * (ε * h) + 2 * (|Ru| + 1) * h ^ 2 with hEerr
    have hEerr0 : 0 ≤ Eerr := by positivity
    have hKEle : (K : ℝ) * Eerr ≤ εtot := by
      have e : (K : ℝ) * Eerr = 4 * ε * (h * K) + 2 * (|Ru| + 1) * h * (h * K) := by
        rw [hEerr]; ring
      rw [e, hhK]
      nlinarith [mul_nonneg hε0.le hm0, mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ |Ru| + 1)
        hh0.le) hm0, mul_nonneg (by positivity : (0:ℝ) ≤ |Ru| + 1) hh0.le]
    have hstep' : ∀ k < K, ‖mob c (ev U (z (k + 1))) -
        ((1 - h * χ (mob c (ev U (z k))) : ℝ) : ℂ) * mob c (ev U (z k))‖ ≤ Eerr := by
      intro k hk
      have i1 := inv k hk.le 1 x hx
      have i2 := inv (k + 1) hk 1 x hx
      rw [← hzk] at i1 i2
      have e : cl ((K : ℝ) * 1 - k) = 1 := by
        have : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
        unfold cl
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have d4 := (hs 1 (by simp) _ i1.2.2.2.2.1).2.2.2
      have hzs : stp (1, z k) = z (k + 1) := by rw [hzk, hzk, hQs]; simp only [e]
      rw [hzs, one_mul] at d4
      have hun : ‖ev U (z k)‖ ≤ |Ru| + 1 := by
        have h8 : k * (ε * h) ≤ 1 := by
          have := hKle k hk.le
          calc k * (ε * h) = ε * (h * k) := by ring
            _ ≤ ε * m := by gcongr
            _ ≤ 1 := by nlinarith
        linarith [i1.2.2.2.1, hRu' x hx]
      have hT0 : 0 ≤ h * χ (mob c (ev U (z k))) := mul_nonneg hh0.le (hχ0 _)
      have hT1 : h * χ (mob c (ev U (z k))) ≤ h := by
        have := hχ1 (mob c (ev U (z k))); nlinarith
      refine (mob_step hT0 (hT1.trans hh1.le) i1.2.2.2.2.2 i2.2.2.2.2.2 d4).trans ?_
      rw [hEerr]
      gcongr
    have hone : ∀ w : ℂ, (δ₀ : ℝ) / 2 ≤ ‖w‖ → ‖w‖ ≤ R + 1 →
        (∃ a ∈ A, ‖w / (‖w‖ : ℂ) - a‖ < η) → χ w = 1 := by
      rintro w hw1 hw2 ⟨a, ha, hwa⟩
      have hth : w / (‖w‖ : ℂ) ∈ thickening η A :=
        Metric.mem_thickening_iff.2 ⟨a, ha, by rw [dist_eq_norm]; exact hwa⟩
      obtain ⟨q, hq, hqb⟩ := mem_iUnion₂.1 (hηA hth)
      rw [mem_ball, dist_eq_norm] at hqb
      rw [hχdef]
      exact chi_eq_one hδ₀ hw1 hw2 hq (ht0 q hq) hqb
    have hs0 : ‖mob c (ev U (z 0))‖ ≤ R := by
      rw [hzk, hQ0]
      have := mob_le (hcq' x hx)
      linarith [hRu' x hx]
    have hKpow : (1 - h) ^ K * (R : ℝ) < δ₀ := by
      have h1 : (1 - h) ^ K ≤ Real.exp (-(m : ℝ)) := by
        calc (1 - h) ^ K ≤ (Real.exp (-h)) ^ K := by
              refine pow_le_pow_left₀ (by linarith) ?_ K
              have := Real.add_one_le_exp (-h); linarith
          _ = Real.exp (-(m : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; rw [← hhK]; ring
      calc (1 - h) ^ K * (R : ℝ) ≤ Real.exp (-(m : ℝ)) * R := mul_le_mul_of_nonneg_right h1 hR0
        _ < δ₀ := by rw [mul_comm]; exact hmexp
    have hAK : mob c (ev U (z K)) / (‖mob c (ev U (z K))‖ : ℂ) ∈ A := by
      rw [div_norm_eq_exp hcone.1, hAdef]
      exact ⟨_, ⟨hcone.2.1.le, hcone.2.2.le⟩, rfl⟩
    have hηδ : 0 < η * (δ₀ : ℝ) := mul_pos hη hδ₀
    have hKE3 : 2 * ((K : ℝ) * Eerr) < η * δ₀ := by linarith
    exact planar (h := h) (δ := δ) (δ₀ := δ₀) (R := R) (η := η) (E := Eerr) χ A
      (fun k => mob c (ev U (z k))) K hχ0 hχ1 hh0 hh1 hδ₀ hEerr0
      (hKEle.trans hε1) (hKEle.trans hε2) hKE3 hstep' hs0 hKpow hone hge' hAK

end SemialgMoments.EtS2

/-- **S2 on `Y`: the push** (paper, Proposition 4.5). -/
theorem SemialgMoments.etPush : SemialgMoments.EtPush := SemialgMoments.EtS2.etPush

end
