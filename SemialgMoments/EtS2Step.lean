module

public import SemialgMoments.EtS2Taylor

/-!
# S2 on `Y`: the field and one step
-/

open MvPolynomial Filter Topology Set Metric
open OAI.NumberTheory.Transcendence Problem26 Problem26.Thimble

@[expose] public section
noncomputable section

namespace SemialgMoments.EtS2

variable {n N : ℕ} (S : EtData n N) (U : MvPolynomial (Fin N) ℂ)

/-- The displacement `Λ w` in the base coordinates. -/
def lam (Z : Fin N → ℂ) (w : Fin n → ℂ) : Fin N → ℂ :=
  ∑ j, ((weight (Z (S.c j)) : ℂ) * w j) • (Pi.single (S.c j) (1 : ℂ) : Fin N → ℂ)

/-- `dU(JΛw)`. -/
def Ph1 (Z : Fin N → ℂ) (w : Fin n → ℂ) : ℂ :=
  ∑ j, (weight (Z (S.c j)) : ℂ) * w j * S.dU U j Z

/-- `JΛw`. -/
def Ph2 (Z : Fin N → ℂ) (w : Fin n → ℂ) : Fin N → ℂ :=
  fun k => ∑ j, (weight (Z (S.c j)) : ℂ) * w j * S.E j Z k

variable {S U}

theorem lam_c (Z : Fin N → ℂ) (w : Fin n → ℂ) (j : Fin n) :
    lam S Z w (S.c j) = (weight (Z (S.c j)) : ℂ) * w j := by
  simp [lam, Finset.sum_apply, Pi.single_apply, S.c_inj.eq_iff]

theorem lam_smul (Z : Fin N → ℂ) (w : Fin n → ℂ) (a : ℂ) : lam S Z (a • w) = a • lam S Z w := by
  simp only [lam, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

theorem norm_lam_le (Z : Fin N → ℂ) (w : Fin n → ℂ) : ‖lam S Z w‖ ≤ n * (‖Z‖ * ‖w‖) := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ‖((weight (Z (S.c j)) : ℂ) * w j) • (Pi.single (S.c j) (1 : ℂ) : Fin N → ℂ)‖
        ≤ ‖Z‖ * ‖w‖ := by
    intro j _
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (S2.weight_nonneg _)]
    have h1 : ‖(Pi.single (S.c j) (1 : ℂ) : Fin N → ℂ)‖ ≤ 1 := by
      rw [Pi.norm_single]; simp
    have h2 := (S2.weight_le (Z (S.c j))).trans (norm_le_pi_norm Z _)
    have h3 := norm_le_pi_norm w j
    have h4 := S2.weight_nonneg (Z (S.c j))
    calc _ ≤ weight (Z (S.c j)) * ‖w j‖ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  refine (Finset.sum_le_sum this).trans ?_
  simp

theorem dσ_lam (Z : Fin N → ℂ) (w : Fin n → ℂ) : fderiv ℂ S.σ Z (lam S Z w) = Ph2 S Z w := by
  funext k
  simp [lam, Ph2, EtData.E, map_sum, Finset.sum_apply]

theorem diffU : DifferentiableOn ℂ (fun x => ev U (S.σ x)) S.O := fun Z hZ =>
  ((S2.hasFDerivAt_ev U (S.σ Z)).differentiableAt.comp Z
    (S.σ_diff.differentiableAt (S.open_O.mem_nhds hZ))).differentiableWithinAt

theorem dUσ_lam {Z : Fin N → ℂ} (hZ : Z ∈ S.Y) (w : Fin n → ℂ) :
    fderiv ℂ (fun x => ev U (S.σ x)) Z (lam S Z w) = Ph1 S U Z w := by
  have h1 := (S.σ_diff.differentiableAt (S.open_O.mem_nhds (S.Y_sub hZ))).hasFDerivAt
  have h2 := (S2.hasFDerivAt_ev U (S.σ Z)).comp Z h1
  rw [show (fun x => ev U (S.σ x)) = (fun y => ev U y) ∘ S.σ from rfl, h2.fderiv]
  rw [ContinuousLinearMap.comp_apply, dσ_lam, S2.dpoly_apply, S.σ_id Z hZ]
  simp only [Ph2, Ph1, EtData.dU, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem cont_E (j : Fin n) : ContinuousOn (S.E j) S.O :=
  continuousOn_fderiv S.open_O S.σ_diff _

theorem cont_dU (j : Fin n) : ContinuousOn (S.dU U j) S.O := by
  unfold EtData.dU
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact (MvPolynomial.continuous_eval _).continuousOn.mul
    ((continuous_apply k).comp_continuousOn (cont_E j))

theorem cont_Ph1 : ContinuousOn (fun q : (Fin N → ℂ) × (Fin n → ℂ) => Ph1 S U q.1 q.2)
    (S.O ×ˢ univ) := by
  unfold Ph1
  refine continuousOn_finsetSum _ fun j _ => ?_
  refine ContinuousOn.mul ?_ ((cont_dU j).comp continuous_fst.continuousOn fun q hq => hq.1)
  have := S2.continuous_weight
  exact Continuous.continuousOn (by fun_prop)

theorem cont_Ph2 : ContinuousOn (fun q : (Fin N → ℂ) × (Fin n → ℂ) => Ph2 S q.1 q.2)
    (S.O ×ˢ univ) := by
  unfold Ph2
  refine continuousOn_pi.2 fun k => continuousOn_finsetSum _ fun j _ => ?_
  refine ContinuousOn.mul ?_ ((continuous_apply k).comp_continuousOn
    ((cont_E j).comp continuous_fst.continuousOn fun q hq => hq.1))
  have := S2.continuous_weight
  exact Continuous.continuousOn (by fun_prop)

theorem Ph1_smul (Z : Fin N → ℂ) (w : Fin n → ℂ) (a : ℂ) :
    Ph1 S U Z (a • w) = a * Ph1 S U Z w := by
  simp only [Ph1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Ph2_smul (Z : Fin N → ℂ) (w : Fin n → ℂ) (a : ℂ) :
    Ph2 S Z (a • w) = a • Ph2 S Z w := by
  funext k
  simp only [Ph2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sqrt_gr_le (Z : Fin N → ℂ) : √(EtData.gr Z) ≤ (N + 1) * (1 + ‖Z‖) := by
  have h0 := norm_nonneg Z
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : S3.Nn Z ≤ N * ‖Z‖ ^ 2 := by
    unfold S3.Nn
    refine (Finset.sum_le_card_nsmul _ _ (‖Z‖ ^ 2) fun j _ => ?_).trans (by simp)
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm Z j) 2
  unfold EtData.gr
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith [mul_nonneg hN h0, mul_nonneg hN (sq_nonneg ‖Z‖), mul_nonneg (mul_nonneg hN hN) h0,
    mul_nonneg (mul_nonneg hN hN) (sq_nonneg ‖Z‖), mul_nonneg hN hN]

/-- At a point with `D ≥ c₀` there is a direction in which `U` has derivative `1`, of controlled
size. -/
theorem exists_good {Z : Fin N → ℂ} {c₀ : ℝ} (hc₀ : 0 < c₀) (h : c₀ ≤ S.D U Z) :
    ∃ w : Fin n → ℂ, Ph1 S U Z w = 1 ∧ ‖Ph2 S Z w‖ ≤ 2 / c₀ * ((N + 1) * (1 + ‖Z‖)) ∧
      ‖w‖ ≤ 2 / c₀ := by
  have hlt : c₀ / 2 < S.D U Z := by linarith
  unfold EtData.D at hlt
  obtain ⟨t, ⟨w, hw1, hw2, rfl⟩, ht⟩ := exists_lt_of_lt_csSup (by
    refine ⟨0, 0, by simp, ?_, by simp⟩
    have := S3.Nn_nonneg Z
    simp [S3.Nn, EtData.gr] at this ⊢; linarith) hlt
  change c₀ / 2 < ‖Ph1 S U Z w‖ at ht
  change S3.Nn (Ph2 S Z w) ≤ _ at hw2
  set a := Ph1 S U Z w
  have ha : 0 < ‖a‖ := by linarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 ha
  have hinv : ‖a⁻¹‖ ≤ 2 / c₀ := by
    rw [norm_inv, inv_le_comm₀ ha (by positivity), inv_div]; exact ht.le
  refine ⟨a⁻¹ • w, ?_, ?_, ?_⟩
  · rw [Ph1_smul]; exact inv_mul_cancel₀ ha0
  · rw [Ph2_smul, norm_smul]
    have : ‖Ph2 S Z w‖ ≤ √(EtData.gr Z) := by
      refine pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _) |>.2 fun k => ?_
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Complex.normSq_eq_norm_sq]
      exact (S3.normSq_le_Nn _ k).trans hw2
    exact mul_le_mul hinv (this.trans (sqrt_gr_le Z)) (norm_nonneg _) (by positivity)
  · rw [norm_smul]
    have : ‖w‖ ≤ 1 := by
      refine pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun j => ?_
      have h1 : ‖w j‖ ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans hw1
      nlinarith [norm_nonneg (w j)]
    calc _ ≤ 2 / c₀ * 1 := mul_le_mul hinv this (norm_nonneg _) (by positivity)
      _ = _ := mul_one _

theorem dense_constC (m : ℕ) : Dense {w : Fin m → ℂ | ∀ i, Geo.SA.Const ∅ (w i)} := by
  have := dense_pi (s := fun _ : Fin m => {x : ℂ | Geo.SA.Const ∅ x}) univ
    fun i _ => Geo.SA.dense_const ∅ ℂ
  convert this using 1
  ext w; simp

/-- Bump function. -/
def bmp (z : Fin N → ℂ) (r : ℝ) (Z : Fin N → ℂ) : ℝ := ∏ k, max 0 (r - ‖Z k - z k‖)

theorem bmp_nonneg (z : Fin N → ℂ) (r : ℝ) (Z) : 0 ≤ bmp z r Z :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

theorem cont_bmp (z : Fin N → ℂ) (r : ℝ) : Continuous (bmp z r) := by
  unfold bmp; fun_prop

theorem bmp_pos {z : Fin N → ℂ} {r : ℝ} (hr : 0 < r) {Z} : 0 < bmp z r Z ↔ ‖Z - z‖ < r := by
  rw [pi_norm_lt_iff hr]
  constructor
  · intro h k
    by_contra hk
    push Not at hk
    have : bmp z r Z = 0 := Finset.prod_eq_zero (Finset.mem_univ k)
      (max_eq_left (by simpa using hk))
    linarith
  · intro h
    exact Finset.prod_pos fun k _ => lt_max_of_lt_right (by have := h k; simp at this; linarith)

/-- The averaged direction field. -/
theorem exists_avg {L : Set (Fin N → ℂ)} (hL : IsCompact L) (hLY : L ⊆ S.Y) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hD : ∀ Z ∈ L, c₀ ≤ S.D U Z) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ A : (Fin N → ℂ) → (Fin n → ℂ), Geo.SA ∅ A ∧ Continuous A ∧ ∀ Z ∈ L,
      ‖Ph1 S U Z (A Z) - 1‖ ≤ ε₁ ∧ ‖Ph2 S Z (A Z)‖ ≤ (2 / c₀ * (N + 1) + 1) * (1 + ‖Z‖) ∧
      ‖A Z‖ ≤ 2 / c₀ + 1 := by
  classical
  set C₁ := 2 / c₀ * (N + 1) + 1 with hC₁
  have hloc : ∀ Z₀ : L, ∃ (z : Fin N → ℂ) (r : ℚ) (w : Fin n → ℂ), (∀ k, Geo.SA.Const ∅ (z k)) ∧
      (∀ j, Geo.SA.Const ∅ (w j)) ∧ (0 : ℝ) < r ∧ ‖(Z₀ : Fin N → ℂ) - z‖ < r ∧
      ∀ Z, ‖Z - z‖ < r → ‖Ph1 S U Z w - 1‖ ≤ ε₁ ∧ ‖Ph2 S Z w‖ ≤ C₁ * (1 + ‖Z‖) ∧
        ‖w‖ ≤ 2 / c₀ + 1 := by
    rintro ⟨Z₀, hZ₀⟩
    obtain ⟨w₀, h1, h2, h3⟩ := exists_good hc₀ (hD Z₀ hZ₀)
    have hO : S.O ×ˢ (univ : Set (Fin n → ℂ)) ∈ 𝓝 (Z₀, w₀) :=
      (S.open_O.prod isOpen_univ).mem_nhds ⟨S.Y_sub (hLY hZ₀), trivial⟩
    have c1 := (cont_Ph1 (S := S) (U := U)).continuousAt hO
    have c2 := (cont_Ph2 (S := S)).continuousAt hO
    have e1 : ∀ᶠ q : (Fin N → ℂ) × (Fin n → ℂ) in 𝓝 (Z₀, w₀), ‖Ph1 S U q.1 q.2 - 1‖ < ε₁ :=
      (c1.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simpa [h1] using hε₁)
    have e2 : ∀ᶠ q : (Fin N → ℂ) × (Fin n → ℂ) in 𝓝 (Z₀, w₀),
        ‖Ph2 S q.1 q.2‖ < C₁ * (1 + ‖q.1‖) := by
      refine c2.norm.eventually_lt (by fun_prop) ?_
      refine h2.trans_lt ?_
      have := norm_nonneg Z₀
      simp only [hC₁]; nlinarith
    have e3 : ∀ᶠ q : (Fin N → ℂ) × (Fin n → ℂ) in 𝓝 (Z₀, w₀), ‖q.2‖ < 2 / c₀ + 1 :=
      (continuous_snd.norm.continuousAt).eventually_lt continuousAt_const (by simp; linarith)
    obtain ⟨pa, ha, pb, hb, hab⟩ := Filter.eventually_prod_iff.1
      (nhds_prod_eq (x := Z₀) (y := w₀) ▸ e1.and (e2.and e3))
    obtain ⟨w, hwc, hw⟩ := (dense_constC n).exists_mem_open (isOpen_interior (s := {w | pb w}))
      ⟨w₀, mem_interior_iff_mem_nhds.2 hb⟩
    replace hw : pb w := interior_subset hw
    obtain ⟨R, hR, hRa⟩ := Metric.mem_nhds_iff.1 ha
    obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (half_pos hR)
    obtain ⟨z, hzc, hz⟩ := (dense_constC N).exists_mem_open (isOpen_ball (x := Z₀) (ε := (r : ℝ)))
      ⟨Z₀, mem_ball_self hr0⟩
    rw [mem_ball, dist_comm, dist_eq_norm] at hz
    refine ⟨z, r, w, hzc, hwc, hr0, hz, fun Z hZ => ?_⟩
    have hZa : pa Z := hRa (by
      rw [mem_ball, dist_eq_norm, show Z - Z₀ = (Z - z) - (Z₀ - z) by abel]
      refine (norm_sub_le _ _).trans_lt ?_
      linarith)
    have := hab hZa hw
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  choose z r w hz hw hr hzr hgood using hloc
  obtain ⟨T, hT⟩ := hL.elim_finite_subcover (fun p : L => ball (z p) (r p))
    (fun p => isOpen_ball) (fun Z hZ => mem_iUnion.2 ⟨⟨Z, hZ⟩, by
      rw [mem_ball, dist_eq_norm]; exact hzr ⟨Z, hZ⟩⟩)
  set s : (Fin N → ℂ) → ℝ := fun Z => ∑ p ∈ T, bmp (z p) (r p) Z with hs
  have hsc : Continuous s := continuous_finsetSum _ fun p _ => cont_bmp _ _
  have hspos : ∀ Z ∈ L, 0 < s Z := by
    intro Z hZ
    obtain ⟨p, hp, hZp⟩ := mem_iUnion₂.1 (hT hZ)
    refine Finset.sum_pos' (fun p _ => bmp_nonneg _ _ _) ⟨p, hp, (bmp_pos (hr p)).2 ?_⟩
    rwa [mem_ball, dist_eq_norm] at hZp
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : ℚ, (0 : ℝ) < μ ∧ ∀ Z ∈ L, (μ : ℝ) ≤ s Z := by
    rcases L.eq_empty_or_nonempty with h | h
    · exact ⟨1, by norm_num, by simp [h]⟩
    · obtain ⟨Z, hZ, hmin⟩ := hL.exists_isMinOn h hsc.continuousOn
      obtain ⟨μ, h1, h2⟩ := exists_rat_btwn (hspos Z hZ)
      exact ⟨μ, h1, fun Y hY => h2.le.trans (hmin hY)⟩
  refine ⟨fun Z j => ((∑ p ∈ T, bmp (z p) (r p) Z * w p j : ℂ)) / ((max (s Z) μ : ℝ) : ℂ),
    ?_, ?_, ?_⟩
  · have hw' : ∀ p j, Geo.SA ∅ (fun _ : Fin N → ℂ => w p j) := fun p j => .const (hw p j)
    have hz' : ∀ p j, Geo.SA ∅ (fun _ : Fin N → ℂ => z p j) := fun p j => .const (hz p j)
    simp only [hs]
    unfold bmp
    sadef
  · refine continuous_pi fun j => Continuous.div ?_ ?_ fun Z => ?_
    · exact continuous_finsetSum _ fun p _ =>
        (Complex.continuous_ofReal.comp (cont_bmp _ _)).mul continuous_const
    · exact Complex.continuous_ofReal.comp (hsc.max continuous_const)
    · exact_mod_cast (lt_max_of_lt_right hμ0).ne'
  · intro Z hZ
    have hsp := hspos Z hZ
    have hsC : (s Z : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
    simp only [max_eq_left (hμ Z hZ)]
    set a : L → ℝ := fun p => bmp (z p) (r p) Z / s Z with ha
    have ha0 : ∀ p ∈ T, 0 ≤ a p := fun p _ => div_nonneg (bmp_nonneg _ _ _) hsp.le
    have ha1 : ∑ p ∈ T, a p = 1 := by
      rw [ha, ← Finset.sum_div]; exact div_self hsp.ne'
    have hA : (fun j => (∑ p ∈ T, (bmp (z p) (r p) Z : ℂ) * w p j) / (s Z : ℂ)) =
        ∑ p ∈ T, (a p : ℂ) • w p := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ha, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    rw [hA]
    have hg : ∀ p ∈ T, a p ≠ 0 → ‖Ph1 S U Z (w p) - 1‖ ≤ ε₁ ∧
        ‖Ph2 S Z (w p)‖ ≤ C₁ * (1 + ‖Z‖) ∧ ‖w p‖ ≤ 2 / c₀ + 1 := by
      intro p hp h
      refine hgood p Z ((bmp_pos (hr p)).1 ((bmp_nonneg _ _ _).lt_of_ne fun h' => h ?_))
      simp [ha, ← h']
    -- convex combinations
    have hcomb : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] (v : L → G) (B : ℝ),
        (∀ p ∈ T, a p ≠ 0 → ‖v p‖ ≤ B) → ‖∑ p ∈ T, (a p : ℂ) • v p‖ ≤ B := by
      intro G _ _ v B hv
      calc _ ≤ ∑ p ∈ T, ‖(a p : ℂ) • v p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ T, a p * B := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 p hp)]
            by_cases h : a p = 0
            · simp [h]
            · exact mul_le_mul_of_nonneg_left (hv p hp h) (ha0 p hp)
        _ = B := by rw [← Finset.sum_mul, ha1, one_mul]
    have haC : ∑ p ∈ T, (a p : ℂ) = 1 := by exact_mod_cast ha1
    refine ⟨?_, ?_, hcomb w _ fun p hp h => (hg p hp h).2.2⟩
    · have : Ph1 S U Z (∑ p ∈ T, (a p : ℂ) • w p) - 1 =
          ∑ p ∈ T, (a p : ℂ) • (Ph1 S U Z (w p) - 1) := by
        have e : ∑ p ∈ T, (a p : ℂ) • (Ph1 S U Z (w p) - 1) =
            ∑ p ∈ T, (a p : ℂ) * Ph1 S U Z (w p) - 1 := by
          simp only [smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, haC]
        rw [e]
        congr 1
        simp only [Ph1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact hcomb _ _ fun p hp h => (hg p hp h).1
    · have : Ph2 S Z (∑ p ∈ T, (a p : ℂ) • w p) = ∑ p ∈ T, (a p : ℂ) • Ph2 S Z (w p) := by
        funext k
        simp only [Ph2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact hcomb _ _ fun p hp h => (hg p hp h).2.1

/-- The compact set on which the steps are controlled. -/
def Mset (S : EtData n N) (U : MvPolynomial (Fin N) ℂ) (c : ℂ) (r : ℝ) : Set (Fin N → ℂ) :=
  {Z | Z ∈ S.Y ∧ ‖Z‖ ≤ r ∧ ‖c‖ * ‖ev U Z‖ ≤ 3 / 4}

theorem continuous_ev : Continuous (fun Z : Fin N → ℂ => ev U Z) := MvPolynomial.continuous_eval _

theorem isCompact_Mset (c : ℂ) (r : ℝ) : IsCompact (Mset S U c r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact S.closed_Y.inter ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (continuous_const.mul continuous_ev.norm) continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : Fin N → ℂ)) (r := r)).subset fun Z hZ => ?_
    rw [mem_closedBall, dist_zero_right]; exact hZ.2.1

theorem one_sub_ne {c s : ℂ} (h : ‖c‖ * ‖s‖ ≤ 3 / 4) : 1 - c * s ≠ 0 := by
  intro h0
  have : c * s = 1 := (sub_eq_zero.1 h0).symm
  have h2 : ‖c * s‖ = 1 := by rw [this, norm_one]
  rw [norm_mul] at h2; linarith

theorem cont_mobU (c : ℂ) : ContinuousOn (fun Z => mob c (ev U Z))
    {Z : Fin N → ℂ | ‖c‖ * ‖ev U Z‖ ≤ 3 / 4} := by
  unfold mob
  exact continuous_ev.continuousOn.div
    (continuous_const.sub (continuous_const.mul continuous_ev)).continuousOn
    fun Z hZ => one_sub_ne hZ

set_option maxHeartbeats 1600000 in
/-- **One step of the push.** -/
theorem exists_step (hU : QbarCoeffs U) {c : ℂ} (hc : c ∈ KZ.Qbar) {χ : ℂ → ℝ}
    (hχc : Continuous χ) (hχ0 : ∀ s, 0 ≤ χ s) (hχ1 : ∀ s, χ s ≤ 1) (hχsa : Geo.SA ∅ χ)
    {A : Set ℂ} (hA : IsClosed A) (hχA : ∀ s, χ s ≠ 0 → s ∈ A) {c₀ R' : ℝ} (hc₀ : 0 < c₀)
    (hR' : 0 ≤ R')
    (hlow : ∀ Z ∈ S.Y, ‖c‖ * ‖ev U Z‖ ≤ 3 / 4 → mob c (ev U Z) ∈ A →
      c₀ ≤ S.D U Z ∧ ‖ev U Z‖ ≤ R') :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ r : ℝ, ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℚ, (0 : ℝ) < h →
      (h : ℝ) < h₀ → ∃ stp : ℝ × (Fin N → ℂ) → (Fin N → ℂ), Geo.SA ∅ stp ∧
        ContinuousOn stp (Icc 0 1 ×ˢ Mset S U c r) ∧ (∀ Z ∈ S.Y, stp (0, Z) = Z) ∧
        ∀ θ ∈ Icc (0 : ℝ) 1, ∀ Z ∈ Mset S U c r, stp (θ, Z) ∈ S.Y ∧
          (∀ j, (Z (S.c j) = 0 ∨ Z (S.c j) = 1) → stp (θ, Z) (S.c j) = Z (S.c j)) ∧
          1 + ‖stp (θ, Z)‖ ≤ (1 + h * C₂) * (1 + ‖Z‖) ∧
          ‖ev U (stp (θ, Z)) - (ev U Z - ((θ * h * χ (mob c (ev U Z)) : ℝ) : ℂ) *
            (ev U Z * (1 - c * ev U Z)))‖ ≤ ε * h := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 / c₀ * (N + 1) + 1 := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨2 * R' * C₁ + 1, by positivity, fun r ε hε => ?_⟩
  set M := Mset S U c r with hM
  have hMc : IsCompact M := isCompact_Mset c r
  have hMO : M ⊆ S.O := fun Z hZ => S.Y_sub hZ.1
  set L : Set (Fin N → ℂ) := {Z | Z ∈ M ∧ mob c (ev U Z) ∈ A} with hL
  have hLc : IsCompact L := by
    have : IsClosed (M ∩ (fun Z => mob c (ev U Z)) ⁻¹' A) :=
      ((cont_mobU c).mono fun Z hZ => hZ.2.2).preimage_isClosed_of_isClosed hMc.isClosed hA
    exact hMc.of_isClosed_subset this fun Z hZ => hZ.1
  have hε₁ : 0 < ε / (4 * (R' + 1)) := by positivity
  obtain ⟨Av, hAsa, hAc, hAg⟩ := exists_avg (S := S) (U := U) hLc (fun Z hZ => hZ.1.1) hc₀
    (fun Z hZ => (hlow Z hZ.1.1 hZ.1.2.2 hZ.2).1) hε₁
  obtain ⟨κ, hκ⟩ : ∃ κ : (Fin N → ℂ) → ℂ, κ = fun Z => -((χ (mob c (ev U Z)) : ℂ) *
    (ev U Z * (1 - c * ev U Z))) := ⟨_, rfl⟩
  have hκL : ∀ Z ∈ M, κ Z ≠ 0 → Z ∈ L := fun Z hZ h => ⟨hZ, hχA _ fun h0 => h (by simp [hκ, h0])⟩
  have hκb : ∀ Z ∈ M, ‖κ Z‖ ≤ 2 * R' := by
    intro Z hZ
    by_cases h : κ Z = 0
    · rw [h, norm_zero]; positivity
    have h1 := (hlow Z hZ.1 hZ.2.2 (hκL Z hZ h).2).2
    have h2 : ‖1 - c * ev U Z‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul]; linarith [hZ.2.2]
    have h3 : ‖(χ (mob c (ev U Z)) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]; exact hχ1 _
    simp only [hκ, norm_neg, norm_mul]
    calc _ ≤ 1 * (R' * 2) := by gcongr
      _ = _ := by ring
  obtain ⟨v, hv⟩ : ∃ v : (Fin N → ℂ) → (Fin N → ℂ), v = fun Z => lam S Z (κ Z • Av Z) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = n * (|r| * (2 * R' * (2 / c₀ + 1))) := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; positivity
  have hvb : ∀ Z ∈ M, ‖v Z‖ ≤ B₀ := by
    intro Z hZ
    simp only [hv]
    refine (norm_lam_le _ _).trans ?_
    by_cases h : κ Z = 0
    · simp only [h, zero_smul, norm_zero, mul_zero]; exact hB₀0
    have h1 := (hAg Z (hκL Z hZ h)).2.2
    have h2 : ‖Z‖ ≤ |r| := hZ.2.1.trans (le_abs_self r)
    have h3 := hκb Z hZ
    rw [norm_smul, hB₀]
    gcongr
  obtain ⟨Cs, hCs, ηs, hηs, hqs⟩ := unif_quad S.open_O S.σ_diff hMc hMO
  obtain ⟨Cu, hCu, ηu, hηu, hqu⟩ := unif_quad S.open_O (diffU (S := S) (U := U)) hMc hMO
  refine ⟨min (min ηs ηu / (B₀ + 1)) (min (1 / (Cs * B₀ ^ 2 + 1)) (ε / (2 * (Cu * B₀ ^ 2 + 1)))),
    by positivity, fun h hh0 hh => ?_⟩
  have hh1 : h * (B₀ + 1) ≤ min ηs ηu := by
    have := hh.le.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hh2 : h * (Cs * B₀ ^ 2 + 1) ≤ 1 := by
    have := hh.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have hh3 : h * (2 * (Cu * B₀ ^ 2 + 1)) ≤ ε := by
    have := hh.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have hdisp : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ Z ∈ M, ‖((θ * h : ℝ) : ℂ) • v Z‖ ≤ h * B₀ := by
    intro θ hθ Z hZ
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ.1 hh0.le)]
    have := hvb Z hZ
    have h4 : θ * h ≤ h := by nlinarith [hθ.2]
    gcongr
  have hds : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ Z ∈ M, ‖((θ * h : ℝ) : ℂ) • v Z‖ ≤ min ηs ηu := fun θ hθ Z hZ =>
    (hdisp θ hθ Z hZ).trans (le_trans (by nlinarith) hh1)
  refine ⟨fun p => S.σ (p.2 + ((p.1 * h : ℝ) : ℂ) • v p.2), ?_, ?_, ?_, ?_⟩
  · have h1 : Geo.SA ∅ (fun Z : Fin N → ℂ => ev U Z) :=
      S1.sa_eval_poly fun d => mem_algebraicClosure_iff.1 (hU d)
    have h2 : ∀ {X : Type} [Geo.SACoord X], Geo.SA ∅ (fun _ : X => c) := fun {X} _ =>
      .const (Geo.SA.complex_alg (mem_algebraicClosure_iff.1 hc))
    have h2' : Geo.SA ∅ (fun _ : Fin N → ℂ => c) := h2
    have h3 : Geo.SA ∅ (fun Z => mob c (ev U Z)) := by unfold mob; sadef
    have h4 : Geo.SA ∅ (fun Z => χ (mob c (ev U Z))) := hχsa.comp h3
    have h5 : Geo.SA ∅ κ := by simp only [hκ]; sadef
    have h6 : Geo.SA ∅ v := by
      refine Geo.SA.pi fun k => ?_
      simp only [hv, lam, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, weight]
      sadef
    refine Geo.SA.comp (g := S.σ) S.sa_σ ?_
    refine Geo.SA.pi fun k => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    sadef
  · have hmo : ContinuousOn (fun Z => mob c (ev U Z)) M := (cont_mobU c).mono fun Z hZ => hZ.2.2
    have hκc : ContinuousOn κ M := by
      simp only [hκ]
      exact ((Complex.continuous_ofReal.comp hχc).comp_continuousOn hmo |>.mul
        (continuous_ev.mul (continuous_const.sub (continuous_const.mul continuous_ev))).continuousOn
        ).neg
    have hvc : ContinuousOn v M := by
      simp only [hv, lam]
      refine continuousOn_finsetSum _ fun j _ => ContinuousOn.fun_smul (ContinuousOn.fun_mul ?_ ?_)
        continuousOn_const
      · exact (Complex.continuous_ofReal.comp
          (S2.continuous_weight.comp (continuous_apply _))).continuousOn
      · exact hκc.fun_mul ((continuous_apply j).comp hAc).continuousOn
    refine S.σ_diff.continuousOn.comp (t := S.O) ?_ ?_
    · refine continuous_snd.continuousOn.fun_add (ContinuousOn.fun_smul ?_ ?_)
      · exact Continuous.continuousOn (by fun_prop)
      · exact hvc.comp continuous_snd.continuousOn fun p hp => hp.2
    · exact fun p hp => (hqs p.2 hp.2 _ ((hds p.1 hp.1 p.2 hp.2).trans (min_le_left _ _))).1
  · intro Z hZ
    simp [S.σ_id Z hZ]
  · intro θ hθ Z hZ
    have hτ : ‖((θ * h : ℝ) : ℂ)‖ ≤ h := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ.1 hh0.le)]
      nlinarith [hθ.2]
    obtain ⟨hin, hs2⟩ := hqs Z hZ _ ((hds θ hθ Z hZ).trans (min_le_left _ _))
    obtain ⟨-, hu2⟩ := hqu Z hZ _ ((hds θ hθ Z hZ).trans (min_le_right _ _))
    have hsq : ‖((θ * h : ℝ) : ℂ) • v Z‖ ^ 2 ≤ h * (h * B₀ ^ 2) := by
      calc _ ≤ (h * B₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdisp θ hθ Z hZ) 2
        _ = _ := by ring
    refine ⟨S.σ_mem _ hin, ?_, ?_, ?_⟩
    · intro j hj
      change S.σ _ (S.c j) = _
      rw [S.σ_c _ hin j]
      simp [hv, lam_c, S2.weight_flat hj]
    · rw [S.σ_id Z hZ.1, map_smul, show fderiv ℂ S.σ Z (v Z) = Ph2 S Z (κ Z • Av Z) by rw [hv]; exact dσ_lam _ _]
        at hs2
      have hP : ‖Ph2 S Z (κ Z • Av Z)‖ ≤ 2 * R' * C₁ * (1 + ‖Z‖) := by
        rw [Ph2_smul, norm_smul]
        by_cases hk : κ Z = 0
        · rw [hk, norm_zero, zero_mul]; positivity
        have h1 := (hAg Z (hκL Z hZ hk)).2.1
        rw [← hC₁] at h1
        have h3 := hκb Z hZ
        calc _ ≤ 2 * R' * (C₁ * (1 + ‖Z‖)) := by gcongr
          _ = _ := by ring
      change 1 + ‖S.σ (Z + ((θ * h : ℝ) : ℂ) • v Z)‖ ≤ _
      set Z' := S.σ (Z + ((θ * h : ℝ) : ℂ) • v Z) with hZ'
      have h1 : ‖Z'‖ ≤ ‖Z‖ + h * (2 * R' * C₁ * (1 + ‖Z‖)) + Cs * (h * (h * B₀ ^ 2)) := by
        have e : Z' = Z + ((θ * h : ℝ) : ℂ) • Ph2 S Z (κ Z • Av Z) +
            (Z' - Z - ((θ * h : ℝ) : ℂ) • Ph2 S Z (κ Z • Av Z)) := by abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · rw [norm_smul]; gcongr
        · exact hs2.trans (mul_le_mul_of_nonneg_left hsq hCs)
      have h2 : Cs * (h * (h * B₀ ^ 2)) ≤ h * 1 := by
        rw [show Cs * ((h : ℝ) * (h * B₀ ^ 2)) = h * (h * (Cs * B₀ ^ 2)) by ring]
        refine mul_le_mul_of_nonneg_left ?_ hh0.le
        nlinarith
      nlinarith [norm_nonneg Z, mul_nonneg hh0.le (norm_nonneg Z)]
    · rw [S.σ_id Z hZ.1, map_smul, show fderiv ℂ (fun x => ev U (S.σ x)) Z (v Z) =
        Ph1 S U Z (κ Z • Av Z) by rw [hv]; exact dUσ_lam hZ.1 _, smul_eq_mul] at hu2
      change ‖ev U (S.σ (Z + ((θ * h : ℝ) : ℂ) • v Z)) - _‖ ≤ _
      set u' := ev U (S.σ (Z + ((θ * h : ℝ) : ℂ) • v Z)) with hu'
      have hP : ‖Ph1 S U Z (κ Z • Av Z) - κ Z‖ ≤ ε / 2 := by
        rw [Ph1_smul]
        by_cases hk : κ Z = 0
        · simp [hk]; positivity
        have h1 := (hAg Z (hκL Z hZ hk)).1
        have h3 := hκb Z hZ
        rw [show κ Z * Ph1 S U Z (Av Z) - κ Z = κ Z * (Ph1 S U Z (Av Z) - 1) by ring, norm_mul]
        calc _ ≤ 2 * R' * (ε / (4 * (R' + 1))) := by gcongr
          _ ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
      have e : u' - (ev U Z - ((θ * h * χ (mob c (ev U Z)) : ℝ) : ℂ) *
            (ev U Z * (1 - c * ev U Z))) =
          (u' - ev U Z - ((θ * h : ℝ) : ℂ) * Ph1 S U Z (κ Z • Av Z)) +
            ((θ * h : ℝ) : ℂ) * (Ph1 S U Z (κ Z • Av Z) - κ Z) := by
        simp only [hκ]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖((θ * h : ℝ) : ℂ) * (Ph1 S U Z (κ Z • Av Z) - κ Z)‖ ≤ h * (ε / 2) := by
        rw [norm_mul]; gcongr
      have h3 : Cu * (h * (h * B₀ ^ 2)) ≤ h * (ε / 2) := by
        rw [show Cu * ((h : ℝ) * (h * B₀ ^ 2)) = h * (h * (Cu * B₀ ^ 2)) by ring]
        refine mul_le_mul_of_nonneg_left ?_ hh0.le
        nlinarith
      have h4 := hu2.trans (mul_le_mul_of_nonneg_left hsq hCu)
      linarith

end SemialgMoments.EtS2

end
