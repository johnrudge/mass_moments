module

public import Problem26.Thimble.S2Planar
public import Problem26.Thimble.S2Cut
public import Problem26.Thimble.S2Field

/-!
# S2: the push (paper, Proposition 9.1)

`Problem26.Thimble.s2Push : S2Push n` for every `n`. `Ψ = E^{mN} ∘ emb` with the Euler map
`E = id + hV` (`S2Field.lean`), the cut-off `χ` (`S2Cut.lean`), uniform first-order Taylor
(`S2Taylor.lean`) and the planar backward argument (`S2Planar.lean`).
-/

open MvPolynomial Filter Topology Set Metric
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace Problem26.Thimble.S2

variable {n : ℕ}

theorem isOpen_openCone' {γ₁ γ₂ : ℝ} (hγ₂ : γ₂ ≤ Real.pi) : IsOpen (openCone γ₁ γ₂) := by
  have : openCone γ₁ γ₂ = Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo γ₁ γ₂ := by
    ext s
    simp only [openCone, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo,
      Complex.mem_slitPlane_iff_arg]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨⟨(h2.trans_le hγ₂).ne, h0⟩, h1, h2⟩
    · rintro ⟨⟨_, h0⟩, h1, h2⟩; exact ⟨h0, h1, h2⟩
  rw [this]
  exact ContinuousOn.isOpen_inter_preimage
    (fun s hs => (Complex.continuousAt_arg hs).continuousWithinAt) Complex.isOpen_slitPlane
    isOpen_Ioo

theorem arg_exp_I {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring]

theorem div_norm_eq_exp {s : ℂ} (hs : s ≠ 0) :
    s / (‖s‖ : ℂ) = Complex.exp (Complex.arg s * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I s
  have hn : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hs).ne'
  rw [div_eq_iff hn, mul_comm]
  exact h.symm

theorem arg_div_norm (s : ℂ) : Complex.arg (s / (‖s‖ : ℂ)) = Complex.arg s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have : s / (‖s‖ : ℂ) = s * ((‖s‖⁻¹ : ℝ) : ℂ) := by push_cast; rw [div_eq_mul_inv]
  rw [this, Complex.arg_mul_real (inv_pos.2 (norm_pos_iff.2 hs))]

theorem continuous_emb : Continuous (emb : (Fin n → ℝ) → (Fin n → ℂ)) :=
  continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)

theorem norm_emb_le {x : Fin n → ℝ} (hx : x ∈ cube n) : ‖emb x‖ ≤ 1 := by
  refine pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun j => ?_
  simp only [emb, Complex.norm_real, Real.norm_eq_abs]
  have h0 := hx.1 j
  have h1 := hx.2 j
  simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
  rw [abs_of_nonneg h0]; exact h1

theorem sa_emb : Geo.SA ∅ (emb : (Fin n → ℝ) → (Fin n → ℂ)) := by
  unfold emb; sadef

end Problem26.Thimble.S2

namespace Problem26.Thimble

open S2

/-- **S2** holds for every `n` (paper, Proposition 9.1). -/
theorem s2Push (n : ℕ) : S2Push n := by
  intro f hf α₁ γ₁ γ₂ α₂ h1 h2 h3 h4 h5 hD δ hδ
  -- the arc `A` and the cone `O`
  set A : Set ℂ := (fun θ : ℝ => Complex.exp (θ * Complex.I)) '' Icc γ₁ γ₂ with hAdef
  have hAc : IsCompact A := isCompact_Icc.image (by fun_prop)
  have hO : IsOpen (openCone α₁ α₂) := isOpen_openCone' h5
  have hAO : A ⊆ openCone α₁ α₂ := by
    rintro _ ⟨θ, ⟨ha, hb⟩, rfl⟩
    have hθ : θ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩ <;> rw [arg_exp_I hθ] <;> linarith
  obtain ⟨t, ht0, ht1, ht2⟩ := exists_cover hAc hO hAO
  obtain ⟨η, hη, hηA⟩ := hAc.exists_thickening_subset_open
    (isOpen_biUnion fun q _ => isOpen_ball) ht2
  obtain ⟨δ₀, hδ₀0, hδ₀δ⟩ := exists_rat_btwn hδ
  have hδ₀ : (0 : ℝ) < δ₀ := by exact_mod_cast hδ₀0
  -- bound on `f` over the cube
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((MvPolynomial.continuous_eval f).comp continuous_emb).continuousOn
  obtain ⟨R, hR⟩ := exists_rat_gt (max C 0)
  have hR0 : (0 : ℝ) ≤ R := ((le_max_right _ _).trans hR.le)
  have hCR : C ≤ R := (le_max_left _ _).trans hR.le
  set χ := chi t (δ₀ : ℝ) (R : ℝ) with hχdef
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
    have hmem : s / (‖s‖ : ℂ) ∈ openCone α₁ α₂ := ht1 q hq (by rw [mem_closedBall, dist_eq_norm]; exact hsq)
    obtain ⟨-, ha, hb⟩ := hmem
    rw [arg_div_norm] at ha hb
    exact ⟨hs0, ha.le, hb.le⟩
  obtain ⟨c₀, hc₀, hc₀D⟩ := hD Aout hAoutc hAoutC
  obtain ⟨c₁, hc₁0, hc₁c₀⟩ := exists_rat_btwn hc₀
  have hc₁ : (0 : ℝ) < c₁ := by exact_mod_cast hc₁0
  have hsupp : ∀ z, χ (ev f z) ≠ 0 → ((c₁ : ℝ)) ^ 2 ≤ D2 f z ∧ ‖ev f z‖ ≤ R + 2 := by
    intro z hz
    have hpos : 0 < χ (ev f z) := lt_of_le_of_ne (chi_nonneg _ _ _ _) (Ne.symm hz)
    obtain ⟨hr1, hr2, q, hq, hqs⟩ := chi_pos hδ₀ ht0 hpos
    have hmem : ev f z ∈ Aout := ⟨hr1.le, hr2.le, q, hq, hqs.le⟩
    have hD' := hc₀D z hmem
    refine ⟨?_, hr2.le⟩
    rw [← Dfun_sq]
    have : (c₁ : ℝ) ≤ Dfun f z := hc₁c₀.le.trans hD'
    nlinarith
  have hχ0 : ∀ s, 0 ≤ χ s := chi_nonneg _ _ _
  have hχ1 : ∀ s, χ s ≤ 1 := chi_le_one _ _ _
  set C₁ : ℝ := (R + 2) / c₁ with hC₁def
  have hC₁ : 0 ≤ C₁ := div_nonneg (by linarith) hc₁.le
  have hV : ∀ z, ‖field f χ ((c₁ : ℝ) ^ 2) z‖ ≤ C₁ * ‖z‖ := fun z =>
    norm_field_le f hχ0 hχ1 hc₁ z (hsupp z) (by linarith)
  have hdf : ∀ z, ∑ j, MvPolynomial.eval z (pderiv j f) * field f χ ((c₁ : ℝ) ^ 2) z j =
      -((χ (ev f z) : ℂ) * ev f z) := fun z =>
    dpoly_field f χ (pow_pos hc₁ 2) z fun h => (hsupp z h).1
  -- number of time units `m`
  obtain ⟨m, hm⟩ := exists_nat_gt ((R : ℝ) / δ₀)
  have hmexp : (R : ℝ) * Real.exp (-(m : ℝ)) < δ₀ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (m : ℝ)
    rw [div_lt_iff₀ hδ₀] at hm
    nlinarith
  set rB : ℝ := Real.exp (C₁ * m) with hrB
  have hrB1 : 1 ≤ rB := Real.one_le_exp (mul_nonneg hC₁ (Nat.cast_nonneg _))
  set εtot : ℝ := min ((δ : ℝ) - δ₀) (min 1 (η * δ₀ / 4)) with hεtot
  have hεtot0 : 0 < εtot := by
    refine lt_min (by linarith) (lt_min one_pos (by have := mul_pos hη hδ₀; linarith))
  set ε' : ℝ := εtot / (m * C₁ * rB + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hεtot0 (by have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hC₁) (by linarith : (0:ℝ) ≤ rB); linarith)
  obtain ⟨η', hη', hTay⟩ := unif_taylor f rB ε' hε'0
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (C₁ * rB / η'))
  have hN2 : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNη : C₁ * rB / η' < N := lt_of_le_of_lt (le_max_right _ _) hN
  set hq : ℚ := 1 / (N : ℚ) with hhq
  have hh : ((hq : ℚ) : ℝ) = 1 / N := by rw [hhq]; push_cast; ring
  set h : ℝ := ((hq : ℚ) : ℝ) with hhdef
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh1 : h < 1 := by rw [hh, div_lt_one hNpos]; linarith
  have hhN : h * N = 1 := by rw [hh]; field_simp
  set E := euler f χ (((c₁ ^ 2 : ℚ)) : ℝ) h with hEdef
  have hcast : (((c₁ ^ 2 : ℚ)) : ℝ) = (c₁ : ℝ) ^ 2 := by push_cast; ring
  set K : ℕ := m * N with hK
  have hhK : h * K = m := by rw [hK]; push_cast; rw [mul_comm (m : ℝ), ← mul_assoc, hhN, one_mul]
  refine ⟨fun x => E^[K] (emb x), ?_, ?_, ?_, ?_, ?_⟩
  · exact Geo.SA.comp (g := E^[K]) (f := emb) (sa_iterate (sa_euler f hf (sa_chi t δ₀ R) _ _) K)
      sa_emb
  · have hc : Continuous E := continuous_euler f (continuous_chi t hδ₀ R) (by rw [hcast]; exact pow_pos hc₁ 2) h
    exact ((hc.iterate K).comp continuous_emb).measurable
  · have hc : Continuous E := continuous_euler f (continuous_chi t hδ₀ R) (by rw [hcast]; exact pow_pos hc₁ 2) h
    exact ((hc.iterate K).comp continuous_emb).continuousOn
  · intro x hx j hj
    exact iterate_euler_flat f χ _ h K (z := emb x) (j := j)
      (by simp only [emb]; rcases hj with h' | h' <;> simp [h'])
  · intro x hx hcone
    by_contra hge
    push Not at hge
    -- the orbit
    set z : ℕ → (Fin n → ℂ) := fun k => E^[k] (emb x) with hz
    have hzsucc : ∀ k, z (k + 1) = E (z k) := fun k => Function.iterate_succ_apply' _ _ _
    have hEz : ∀ w, ‖E w‖ ≤ (1 + h * C₁) * ‖w‖ := by
      intro w
      have : E w = w + fun j => (h : ℂ) * field f χ ((c₁ : ℝ) ^ 2) w j := by
        funext j; simp [hEdef, euler, hcast]
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖fun j => (h : ℂ) * field f χ ((c₁ : ℝ) ^ 2) w j‖ ≤ h * (C₁ * ‖w‖) := by
        refine pi_norm_le_iff_of_nonneg (mul_nonneg hh0.le (mul_nonneg hC₁ (norm_nonneg _))) |>.2 fun j => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans (hV w)) hh0.le
      nlinarith
    have hzb : ∀ k ≤ K, ‖z k‖ ≤ rB := by
      have hgr : ∀ k, ‖z k‖ ≤ (1 + h * C₁) ^ k := by
        intro k
        induction k with
        | zero => simpa [hz] using norm_emb_le hx
        | succ k ih =>
          rw [hzsucc, pow_succ]
          refine (hEz _).trans ?_
          have : 0 ≤ 1 + h * C₁ := by have := mul_nonneg hh0.le hC₁; linarith
          nlinarith
      intro k hk
      refine (hgr k).trans ?_
      calc (1 + h * C₁) ^ k ≤ (1 + h * C₁) ^ K :=
            pow_le_pow_right₀ (by nlinarith) hk
        _ ≤ (Real.exp (h * C₁)) ^ K := by
            refine pow_le_pow_left₀ (by have := mul_nonneg hh0.le hC₁; linarith) ?_ K
            have := Real.add_one_le_exp (h * C₁); linarith
        _ = rB := by
            rw [← Real.exp_nat_mul, hrB]; congr 1
            rw [show (K : ℝ) * (h * C₁) = (h * K) * C₁ by ring, hhK, mul_comm]
    -- the planar data
    set Eerr : ℝ := ε' * (h * (C₁ * rB)) with hEerr
    have hEerr0 : 0 ≤ Eerr := mul_nonneg hε'0.le (mul_nonneg hh0.le (mul_nonneg hC₁ (by linarith)))
    have hKE : (K : ℝ) * Eerr = m * ε' * C₁ * rB := by
      rw [hEerr]
      have : (K : ℝ) * (ε' * (h * (C₁ * rB))) = (h * K) * ε' * C₁ * rB := by ring
      rw [this, hhK]
    have hKEle : (K : ℝ) * Eerr ≤ εtot := by
      rw [hKE, hε']
      have hden : 0 < (m : ℝ) * C₁ * rB + 1 := by have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hC₁) (by linarith : (0:ℝ) ≤ rB); linarith
      rw [show (m : ℝ) * (εtot / (m * C₁ * rB + 1)) * C₁ * rB =
        εtot * ((m * C₁ * rB) / (m * C₁ * rB + 1)) by field_simp]
      have : (m : ℝ) * C₁ * rB / (m * C₁ * rB + 1) ≤ 1 := by
        rw [div_le_one hden]; linarith
      nlinarith
    have hε1 : εtot ≤ (δ : ℝ) - δ₀ := min_le_left _ _
    have hε2 : εtot ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hε3 : εtot ≤ η * δ₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hstep : ∀ k < K, ‖ev f (z (k + 1)) - ((1 - h * χ (ev f (z k)) : ℝ) : ℂ) * ev f (z k)‖
        ≤ Eerr := by
      intro k hk
      set w : Fin n → ℂ := fun j => (h : ℂ) * field f χ ((c₁ : ℝ) ^ 2) (z k) j with hw
      have hzw : z (k + 1) = z k + w := by
        rw [hzsucc]; funext j; simp [hEdef, euler, hcast, hw]
      have hwn : ‖w‖ ≤ h * (C₁ * rB) := by
        refine pi_norm_le_iff_of_nonneg (mul_nonneg hh0.le (mul_nonneg hC₁ (by linarith))) |>.2 fun j => ?_
        rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
        refine mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans ((hV _).trans ?_)) hh0.le
        exact mul_le_mul_of_nonneg_left (hzb k hk.le) hC₁
      have hwη : ‖w‖ ≤ η' := by
        refine hwn.trans ?_
        rw [hh, div_mul_eq_mul_div, one_mul, div_le_iff₀ hNpos]
        rw [div_lt_iff₀ hη'] at hNη
        linarith
      have hT := hTay (z k) (hzb k hk.le) w hwη
      have hsum : ∑ j, MvPolynomial.eval (z k) (pderiv j f) * w j =
          (h : ℂ) * -((χ (ev f (z k)) : ℂ) * ev f (z k)) := by
        rw [← hdf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hw]; ring
      have heq : ev f (z (k + 1)) - ((1 - h * χ (ev f (z k)) : ℝ) : ℂ) * ev f (z k) =
          ev f (z k + w) - ev f (z k) - ∑ j, MvPolynomial.eval (z k) (pderiv j f) * w j := by
        rw [hsum, hzw]; push_cast; ring
      rw [heq]
      refine hT.trans ?_
      rw [hEerr]
      exact mul_le_mul_of_nonneg_left hwn hε'0.le
    have hone : ∀ w : ℂ, (δ₀ : ℝ) / 2 ≤ ‖w‖ → ‖w‖ ≤ R + 1 →
        (∃ a ∈ A, ‖w / (‖w‖ : ℂ) - a‖ < η) → χ w = 1 := by
      rintro w hw1 hw2 ⟨a, ha, hwa⟩
      have hth : w / (‖w‖ : ℂ) ∈ thickening η A :=
        Metric.mem_thickening_iff.2 ⟨a, ha, by rw [dist_eq_norm]; exact hwa⟩
      obtain ⟨q, hq, hqb⟩ := mem_iUnion₂.1 (hηA hth)
      rw [mem_ball, dist_eq_norm] at hqb
      exact chi_eq_one hδ₀ hw1 hw2 hq (ht0 q hq) hqb
    have hs0 : ‖ev f (z 0)‖ ≤ R := (hC x hx).trans hCR
    have hKpow : (1 - h) ^ K * (R : ℝ) < δ₀ := by
      have h1 : (1 - h) ^ K ≤ Real.exp (-(m : ℝ)) := by
        calc (1 - h) ^ K ≤ (Real.exp (-h)) ^ K := by
              refine pow_le_pow_left₀ (by linarith) ?_ K
              have := Real.add_one_le_exp (-h); linarith
          _ = Real.exp (-(m : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; rw [← hhK]; ring
      calc (1 - h) ^ K * (R : ℝ) ≤ Real.exp (-(m : ℝ)) * R := mul_le_mul_of_nonneg_right h1 hR0
        _ < δ₀ := by rw [mul_comm]; exact hmexp
    have hsK0 : ev f (z K) ≠ 0 := hcone.1
    have hAK : ev f (z K) / (‖ev f (z K)‖ : ℂ) ∈ A := by
      rw [div_norm_eq_exp hsK0]
      exact ⟨_, ⟨hcone.2.1.le, hcone.2.2.le⟩, rfl⟩
    have hηδ : 0 < η * (δ₀ : ℝ) := mul_pos hη hδ₀
    have hKE3 : 2 * ((K : ℝ) * Eerr) < η * δ₀ := by linarith
    exact planar (h := h) (δ := δ) (δ₀ := δ₀) (R := R) (η := η) (E := Eerr) χ A
      (fun k => ev f (z k)) K hχ0 hχ1 hh0 hh1 hδ₀ hEerr0
      (hKEle.trans hε1) (hKEle.trans hε2) hKE3 hstep hs0 hKpow hone hge hAK

end Problem26.Thimble

end
