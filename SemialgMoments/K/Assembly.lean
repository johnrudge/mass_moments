module

public import SemialgMoments.Assembly
public import SemialgMoments.K.Base
public import SemialgMoments.K.Et
public import SemialgMoments.K.ThimbleClaims
public import SemialgMoments.K.ThimbleE2
public import SemialgMoments.K.ThmZMeas

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `SemialgMoments.Assembly`. -/

open MeasureTheory MvPolynomial Filter Topology Set
open OAI.NumberTheory.Transcendence
open_orig Problem26 Problem26.Thimble

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

namespace SemialgMoments.K

theorem sa_etJac {n N : ℕ} (c : Fin n → Fin N) {f : MvPolynomial (Fin N) ℂ} (hf : QbarCoeffs f)
    {P : (Fin (n + 1) → ℝ) → (Fin N → ℂ)} (hP : Geo.SA kk P) : Geo.SA kk (etJac c f P) := by
  have h0 : Geo.SA kk (fun w => (starRingEnd ℂ) (ev f (P w))) := by
    have := sa_ev_comp hf hP; sadef
  have hj : ∀ j : Fin n, Geo.SA kk (fun w => P w (c j)) :=
    fun j => (Geo.SA.app (Geo.SA.self) (c j)).comp hP
  have hD0 := sa_partials' h0
  have hDj := fun j => sa_partials' (hj j)
  unfold etJac
  refine K.sa_det ?_
  refine Geo.SA.pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hD0
  · simpa using hDj j

/-- The thimble theorem for one piece with apex `0`. -/
theorem etThimble_base (h2 : EtPush) (h3 : EtContract) (h4 : EtStokes) (p : Piece)
    (hKDf : (p.S.KD p.U).Finite) (c : ℂ) (hc : c ∈ Qb)
    (hcU : ∀ x ∈ cube p.n, ‖c‖ * (‖ev p.U (p.q x)‖ + 1) ≤ 1 / 2)
    (γ₁ γ₂ : ℝ) (hγ : GoodAngles γ₁ γ₂)
    (hKD : ∀ s, mob c s ∈ closedCone γ₁ γ₂ → s ∉ p.S.KD p.U) :
    HasThimble p.int 0 1 c γ₁ γ₂ := by
  obtain ⟨hγ₁, hγγ, hγ₂, -, hq₁, hq₂⟩ := hγ
  obtain ⟨n, N, S, q, hqsa, hqc, hqY, hqb, U, B, hU, hB⟩ := p
  simp only at hKDf hcU hKD
  -- 1. the cone
  obtain ⟨α₁, α₂, hα₁, hαγ, hγα, hα₂, hα⟩ := exists_enlarge (hKDf.image (mob c)) hγ₁ hγ₂ (by
    rintro _ ⟨s, hs, rfl⟩ h; exact hKD s h hs)
  -- 2. the contraction
  obtain ⟨δ, hδ, G, hGsa, -, hGc, hG0, hGY, hGf, hGV, hGconv, hGbd⟩ :=
    h3 N S.Y S.sa_Y U hU c hc γ₁ γ₂ hγ₁ hγγ hγ₂.le hq₁ hq₂
  -- 3. the push
  obtain ⟨Φ, hΦsa, hΦc, hΦY, hΦ0, hΦf, hΦb, hΦpush⟩ :=
    h2 ⟨n, N, S, q, hqsa, hqc, hqY, hqb, U, B, hU, hB⟩ c hc hcU α₁ γ₁ γ₂ α₂ hα₁ hαγ hγγ hγα hα₂
      (fun s hs hsK => hα _ ⟨s, hsK, rfl⟩ hs) δ hδ
  simp only at Φ hΦsa hΦc hΦY hΦ0 hΦf hΦb hΦpush
  -- 4. the thimble
  set P := thim Φ G with hPdef
  set F : (Fin (n + 1) → ℝ) → ℂ := fun u => ev U (P u) with hFdef
  set g : (Fin (n + 1) → ℝ) → ℂ :=
    (domain n).indicator (fun u => -(ev B (P u) * etJac S.c U P u)) with hgdef
  have hΦmem : ∀ u ∈ domain n, (min (u 0) 1, Fin.tail u) ∈ Icc (0 : ℝ) 1 ×ˢ cube n := fun u hu =>
    ⟨⟨le_min hu.1 zero_le_one, min_le_right _ _⟩, (tail_mem_cube u).2 hu.2.2⟩
  have hsmem : ∀ u ∈ domain n, max (u 0 - 1) 0 ∈ Set.Ico (0 : ℝ) 1 := fun u hu =>
    ⟨le_max_right _ _, max_lt (by linarith [hu.2.1]) one_pos⟩
  have hPc : ContinuousOn P (domain n) := by
    have c1 : Continuous fun u : Fin (n + 1) → ℝ => (min (u 0) 1, Fin.tail u) :=
      (by fun_prop : Continuous fun u : Fin (n + 1) → ℝ => min (u 0) 1).prodMk
        (continuous_pi fun j => continuous_apply _)
    have c2 : Continuous fun u : Fin (n + 1) → ℝ => max (u 0 - 1) 0 := by fun_prop
    exact hGc.comp (c2.continuousOn.prodMk (hΦc.comp c1.continuousOn hΦmem))
      fun u hu => ⟨hsmem u hu, trivial⟩
  have hPsa : Geo.SA kk P := by
    rw [hPdef]; unfold thim Fin.tail
    sadef
  have hPY : ∀ u ∈ domain n, P u ∈ S.Y := fun u hu =>
    hGY _ (hsmem u hu) _ (hΦY _ (hΦmem u hu).1 _ (hΦmem u hu).2)
  have hPf : ∀ u ∈ domain n, ∀ j : Fin n, (u j.succ = 0 ∨ u j.succ = 1) →
      P u (S.c j) = (u j.succ : ℂ) := by
    intro u hu j hj
    have h := hΦf _ (hΦmem u hu).1 _ (hΦmem u hu).2 j hj
    have h' : Φ (min (u 0) 1, Fin.tail u) (S.c j) = (u j.succ : ℂ) := h
    show G _ (S.c j) = _
    rw [hGf _ (hsmem u hu) _ (S.c j) (by rw [h']; rcases hj with h | h <;> simp [h]), h']
  have hP0 : ∀ x ∈ cube n, P (Fin.cons 0 x) = q x := by
    intro x hx
    simp [hPdef, thim, hG0, hΦ0 x hx]
  have hP1 : ∀ u : Fin (n + 1) → ℝ, 1 ≤ u 0 → P u = G (u 0 - 1, Φ (1, Fin.tail u)) := by
    intro u hu
    simp only [hPdef, thim]
    rw [max_eq_left (by linarith), min_eq_right hu]
  have hevU : Continuous fun z : Fin N → ℂ => ev U z := MvPolynomial.continuous_eval U
  have hevB : Continuous fun z : Fin N → ℂ => ev B z := MvPolynomial.continuous_eval B
  have hFsa : Geo.SA kk F := sa_ev_comp hU hPsa
  have hgsa : Geo.SA kk g := by
    classical
    have h1 := sa_ev_comp hB hPsa
    have h2 := sa_etJac S.c hU hPsa
    have hdomsa : Geo.SA kk (fun u : Fin (n + 1) → ℝ => u ∈ domain n) := by
      simp only [domain, mem_ofPred_eq]
      sadef
    have : Geo.SA kk (fun u => if u ∈ domain n then -(ev B (P u) * etJac S.c U P u) else 0) := by
      sadef
    refine this.congr fun u => ?_
    simp only [hgdef, Set.indicator_apply]
  have hregeq : ∀ s, s ∈ reg 0 1 c γ₁ γ₂ ↔ mob c s ∈ openCone γ₁ γ₂ := by
    intro s; simp [reg]
  set V := reg 0 1 c γ₁ γ₂ with hVdef
  -- properness over `V`
  have hprop : ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, T₀ < 2 ∧
      ∀ u ∈ domain n, T₀ ≤ u 0 → F u ∈ V → ‖F u‖ < ε := by
    intro ε hε
    obtain ⟨s₀, hs₀, hconv⟩ := hGconv ε hε
    refine ⟨1 + max s₀ 0, by linarith [max_lt hs₀ one_pos], fun u hu hT hFV => ?_⟩
    have h1u : 1 ≤ u 0 := by linarith [le_max_right s₀ 0]
    have hx : Fin.tail u ∈ cube n := (tail_mem_cube u).2 hu.2.2
    have hPu := hP1 u h1u
    have hsI : u 0 - 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.2.1]⟩
    have hFV' : mob c (ev U (G (u 0 - 1, Φ (1, Fin.tail u)))) ∈ openCone γ₁ γ₂ := by
      rw [← hPu]; exact (hregeq _).1 hFV
    have hsmall := hΦpush _ hx (hGV _ hsI _ hFV')
    have := hconv (u 0 - 1) ⟨by linarith [le_max_left s₀ 0], hsI.2⟩ _ hsmall
    show ‖ev U (P u)‖ < ε
    rw [hPu]; exact this
  have havoid : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∃ T₀ : ℝ, T₀ < 2 ∧
      ∀ u ∈ domain n, T₀ ≤ u 0 → F u ∉ K := by
    intro K hK hKV
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, two_pos, fun u _ _ h => by rw [hKe] at h; exact h⟩
    obtain ⟨s₁, hs₁K, hs₁min⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
    have hε : 0 < ‖s₁‖ := norm_pos_iff.2 fun h0 => by
      have := (hregeq _).1 (hKV hs₁K)
      rw [h0] at this
      exact this.1 (by simp [mob])
    obtain ⟨T₀, hT₀, hT⟩ := hprop _ hε
    refine ⟨T₀, hT₀, fun u hu hTu hFK => ?_⟩
    have hle : ‖s₁‖ ≤ ‖F u‖ := hs₁min hFK
    exact absurd hle (not_le.2 (hT u hu hTu (hKV hFK)))
  have hrat : ∀ T₀ : ℝ, T₀ < 2 → ∃ q : ℚ, 0 < q ∧ T₀ < q ∧ (q : ℝ) < 2 := by
    intro T₀ hT₀
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hT₀ two_pos)
    exact ⟨q, by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hq1),
      lt_of_le_of_lt (le_max_left _ _) hq1, hq2⟩
  have hS4 := fun (q : ℚ) (hq0 : 0 < q) (hq2 : (q : ℝ) < 2) =>
    h4 n N S U B hU hB q P hq0 hPsa (hPc.mono (box_subset_domain hq2))
      (fun u hu => hPY u (box_subset_domain hq2 hu))
      (fun u hu j hj => hPf u (box_subset_domain hq2 hu) j hj)
  have hS4i : ∀ (q : ℚ), 0 < q → (q : ℝ) < 2 →
      IntegrableOn (fun u => ev B (P u) * etJac S.c U P u) (box n q) := by
    intro q hq0 hq2
    have hcB : ContinuousOn (fun u => ev B (P u)) (box n q) :=
      hevB.comp_continuousOn (hPc.mono (box_subset_domain hq2))
    have hk : IsCompact (box n q) := isCompact_Icc
    obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hcB
    exact ((hS4 q hq0 hq2).1.bdd_mul (hcB.aestronglyMeasurable hk.isClosed.measurableSet)
      ((ae_restrict_iff' hk.isClosed.measurableSet).2 (ae_of_all _ hC)))
  -- the bounds on `F`
  have hFcase : ∀ u ∈ domain n, ‖F u‖ ≤ max ‖ev U (Φ (min (u 0) 1, Fin.tail u))‖ 1 :=
    fun u hu => hGbd _ (hsmem u hu) _
  have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ cube n) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨R₁, hR₁⟩ := hcpt.exists_bound_of_continuousOn (hevU.comp_continuousOn hΦc)
  have hgdom : ∀ u, g u ≠ 0 → u ∈ domain n := fun u hu => by
    by_contra h; exact hu (Set.indicator_of_notMem h _)
  refine ⟨n + 1, F, g, hFsa, hgsa, ?_, ?_, ⟨max R₁ 1, fun u hu => ?_⟩, fun u hu => ?_⟩
  · intro K hK hKV
    obtain ⟨T₀, hT₀, hT⟩ := havoid K hK hKV
    obtain ⟨q, hq0, hqT, hq2⟩ := hrat T₀ hT₀
    have hint := hS4i q hq0 hq2
    rw [hgdef, IntegrableOn, integrable_indicator_iff measurableSet_domain, IntegrableOn,
      Measure.restrict_restrict measurableSet_domain]
    refine hint.neg.mono_set fun u hu => ?_
    obtain ⟨hud, huK⟩ := hu
    refine mem_box.2 ⟨hud.1, ?_, hud.2.2⟩
    by_contra hlt
    push Not at hlt
    exact hT u hud (by linarith) huK
  · rintro X ⟨hXs, hXc, hXV⟩
    obtain ⟨T₀, hT₀, hT⟩ := havoid (tsupport X) hXc hXV
    obtain ⟨t, hq0, hqT, hq2⟩ := hrat T₀ hT₀
    have hS := (hS4 t hq0 hq2).2 X hXs hXc
    have hq0' : (0 : ℝ) < t := by exact_mod_cast hq0
    have e1 : ∫ u, dbar X (F u) * g u
        = ∫ u in domain n, dbar X (F u) * -(ev B (P u) * etJac S.c U P u) := by
      rw [← integral_indicator measurableSet_domain]
      congr 1; funext u
      by_cases hu : u ∈ domain n <;> simp [hgdef, hu]
    have e2 : ∫ u in domain n, dbar X (F u) * -(ev B (P u) * etJac S.c U P u)
        = ∫ u in box n t, dbar X (F u) * -(ev B (P u) * etJac S.c U P u) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_domain
        (box_subset_domain hq2) fun u hu => ?_
      obtain ⟨hud, hub⟩ := hu
      have hqu : (t : ℝ) < u 0 := by
        by_contra hle
        push Not at hle
        exact hub (mem_box.2 ⟨hud.1, hle, hud.2.2⟩)
      rw [dbar_eq_zero_of_notMem (hT u hud (by linarith)), zero_mul]
    have e3 : ∫ x in cube n, X (ev U (P (Fin.cons (t : ℝ) x))) * ev B (P (Fin.cons (t : ℝ) x))
        * etFaceDet S.c P t x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hmem := cons_mem_domain (t := (t : ℝ)) hq0'.le hq2 hx
      rw [image_eq_zero_of_notMem_tsupport (hT _ hmem (by simpa using hqT.le)), zero_mul, zero_mul]
    have e4 : ∫ x in cube n, X (ev U (P (Fin.cons 0 x))) * ev B (P (Fin.cons 0 x))
          * etFaceDet S.c P 0 x
        = ∫ x in cube n, X (ev U (q x)) * ev B (q x) := by
      rw [← setIntegral_congr_set (cube_ae_eq n), ← setIntegral_congr_set (cube_ae_eq n)]
      have ho : IsOpen (Set.pi univ fun _ : Fin n => Ioo (0 : ℝ) 1) :=
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
      have hsub : (Set.pi univ fun _ : Fin n => Ioo (0 : ℝ) 1) ⊆ cube n := fun x hx =>
        cube_iff.2 fun j => ⟨(hx j trivial).1.le, (hx j trivial).2.le⟩
      refine setIntegral_congr_fun ho.measurableSet fun x hx => ?_
      have hdet : etFaceDet S.c P 0 x = 1 := by
        unfold etFaceDet faceDet
        have hfd : ∀ j : Fin n, fderiv ℝ (fun y : Fin n → ℝ => P (Fin.cons 0 y) (S.c j)) x
            = fderiv ℝ (fun y : Fin n → ℝ => ((y j : ℝ) : ℂ)) x := fun j =>
          Filter.EventuallyEq.fderiv_eq (by
            filter_upwards [ho.mem_nhds hx] with y hy
            rw [hP0 y (hsub hy), hqb y (hsub hy) j])
        have hd : ∀ j k : Fin n, fderiv ℝ (fun y : Fin n → ℝ => ((y j : ℝ) : ℂ)) x
            (Pi.single k 1) = if j = k then 1 else 0 := by
          intro j k
          rw [show (fun y : Fin n → ℝ => ((y j : ℝ) : ℂ)) = ⇑(Complex.ofRealCLM.comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) from rfl,
            ContinuousLinearMap.fderiv]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [Pi.single_apply, hjk]
        convert Matrix.det_one (n := Fin n) (R := ℂ) using 2
        ext j k
        rw [Matrix.of_apply, hfd j, hd j k, Matrix.one_apply]
      simp only [hP0 x (hsub hx), hdet, mul_one]
    show _ = ∫ x in cube n, X (ev U (q x)) * ev B (q x)
    rw [e1, e2]
    calc ∫ u in box n t, dbar X (F u) * -(ev B (P u) * etJac S.c U P u)
        = -(∫ u in box n t, dbar X (ev U (P u)) * (ev B (P u) * etJac S.c U P u)) := by
          rw [← integral_neg]; congr 1; funext u; ring
      _ = ∫ x in cube n, X (ev U (q x)) * ev B (q x) := by rw [hS, e3, e4]; ring
  · have hu' := hgdom u hu
    exact (hFcase u hu').trans (max_le_max (hR₁ _ (hΦmem u hu')) le_rfl)
  · have hu' := hgdom u hu
    have hm := hΦmem u hu'
    have h1 := hΦb _ hm.1 _ hm.2
    have h0 := hcU _ hm.2
    have h0' : ‖c‖ * 1 ≤ 3 / 4 := by
      nlinarith [mul_nonneg (norm_nonneg c) (norm_nonneg (ev U (q (Fin.tail u))))]
    rw [sub_zero, one_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hFcase u hu') (norm_nonneg c)).trans ?_
    rcases max_choice ‖ev U (Φ (min (u 0) 1, Fin.tail u))‖ 1 with h | h <;> rw [h]
    · exact h1
    · exact h0'

/-! ## Reduction to apex `0` -/

theorem D_affU {n N : ℕ} (S : EtData n N) (a ω : ℂ) (U : MvPolynomial (Fin N) ℂ) (z) :
    S.D (affU a ω U) z = ‖ω‖ * S.D U z := by
  have hd : ∀ j, S.dU (affU a ω U) j z = ω * S.dU U j z := by
    intro j
    simp only [EtData.dU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [affU, Derivation.leibniz]
    ring
  have hs : ∀ w : Fin n → ℂ, ‖∑ j, (weight (z (S.c j)) : ℂ) * w j * S.dU (affU a ω U) j z‖
      = ‖ω‖ * ‖∑ j, (weight (z (S.c j)) : ℂ) * w j * S.dU U j z‖ := by
    intro w
    rw [← norm_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd]; ring
  unfold EtData.D
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (norm_nonneg ω)]
  congr 1
  ext t
  simp only [hs, mem_ofPred_eq, mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨w, h1, h2, rfl⟩
    exact ⟨_, ⟨w, h1, h2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, h1, h2, rfl⟩, rfl⟩
    exact ⟨w, h1, h2, rfl⟩

theorem KD_affU {n N : ℕ} (S : EtData n N) (a : ℂ) {ω : ℂ} (hω : ω ≠ 0)
    (U : MvPolynomial (Fin N) ℂ) {s : ℂ} (hs : s ∈ S.KD (affU a ω U)) : a + ω⁻¹ * s ∈ S.KD U := by
  obtain ⟨z, hz, hD, hl⟩ := hs
  refine ⟨z, hz, ?_, ?_⟩
  · have := hD.const_mul ‖ω‖⁻¹
    simpa only [D_affU, mul_zero, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hω)] using this
  · have := (hl.const_mul ω⁻¹).const_add a
    simpa only [ev_affU, inv_mul_cancel_left₀ hω, add_sub_cancel] using this

theorem qbar_affU {N : ℕ} {a ω : ℂ} (ha : a ∈ Qb) (hω : ω ∈ Qb)
    {U : MvPolynomial (Fin N) ℂ} (hU : QbarCoeffs U) : QbarCoeffs (affU a ω U) := by
  intro d
  classical
  rw [affU, coeff_C_mul, coeff_sub, coeff_C]
  refine mul_mem hω (sub_mem (hU d) ?_)
  split
  · exact ha
  · exact zero_mem _

theorem HasThimble.affine {ν ν' : (ℂ → ℂ) → ℂ} {a ω c : ℂ} (ha : a ∈ Qb) (hωq : ω ∈ Qb)
    (hω : ω ≠ 0) {γ₁ γ₂ : ℝ} (h : HasThimble ν' 0 1 c γ₁ γ₂)
    (hν : ∀ X, ν' (fun s => X (a + ω⁻¹ * s)) = ν X) : HasThimble ν a ω c γ₁ γ₂ := by
  obtain ⟨N, F, g, hF, hg, hloc, hb, ⟨R, hR⟩, hR'⟩ := h
  have hsa : ∀ x ∈ Qb, Geo.SA kk (fun _ : Fin N → ℝ => x) := fun x hx =>
    sa_qbar hx
  have s1 := hsa a ha
  have s2 := hsa ω⁻¹ (inv_mem hωq)
  have hback : ∀ s, ω * (a + ω⁻¹ * s - a) = s := fun s => by field_simp; ring
  have hκ : (starRingEnd ℂ) ω⁻¹ ≠ 0 := by simpa using hω
  have hreg : ∀ s, s ∈ reg 0 1 c γ₁ γ₂ ↔ a + ω⁻¹ * s ∈ reg a ω c γ₁ γ₂ := fun s => by
    simp only [reg, mem_ofPred_eq, hback, sub_zero, one_mul]
  have hfwd : ∀ s, a + ω⁻¹ * (ω * (s - a)) = s := fun s => by field_simp; ring
  have himg : ∀ K ⊆ reg a ω c γ₁ γ₂, (fun s => ω * (s - a)) '' K ⊆ reg 0 1 c γ₁ γ₂ := by
    rintro K hK _ ⟨s, hs, rfl⟩
    rw [hreg, hfwd]; exact hK hs
  refine ⟨N, fun u => a + ω⁻¹ * F u, fun u => (starRingEnd ℂ) ω⁻¹ * g u, by sadef, by sadef,
    ?_, ?_, ⟨‖a‖ + ‖ω⁻¹‖ * R, fun u hu => ?_⟩, fun u hu => ?_⟩
  · intro K hK hKV
    have := hloc _ (hK.image (f := fun s => ω * (s - a)) (by fun_prop)) (himg K hKV)
    refine (this.mono_set fun u hu => ?_).const_mul _
    exact ⟨_, hu, hback _⟩
  · rintro X ⟨hX, hXc, hXV⟩
    have hX' : IsTestFn (reg 0 1 c γ₁ γ₂) (fun s => X (a + ω⁻¹ * s)) := by
      have hsupp : ∀ s, s ∉ (fun s => ω * (s - a)) '' tsupport X → X (a + ω⁻¹ * s) = 0 := by
        intro s hs
        refine image_eq_zero_of_notMem_tsupport fun h => hs ⟨_, h, hback s⟩
      have hk : IsCompact ((fun s => ω * (s - a)) '' tsupport X) :=
        hXc.isCompact.image (by fun_prop)
      refine ⟨hX.comp (by fun_prop), HasCompactSupport.intro hk hsupp, ?_⟩
      refine (closure_minimal (fun s hs => ?_) hk.isClosed).trans (himg _ hXV)
      by_contra h
      exact hs (hsupp s h)
    rw [← hν, ← hb _ hX']
    congr 1; funext u
    rw [dbar_comp_affine (hX.differentiable (by simp))]
    ring
  · refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hR u (right_ne_zero_of_mul hu)) (norm_nonneg _)
  · have := hR' u (right_ne_zero_of_mul hu)
    rwa [hback, ← one_mul (F u), ← sub_zero (F u)]

/-- **Thimble theorem for one piece** (paper, Theorem 4.2) from the blocks. -/
theorem etThimble_of_blocks (h1 : EtKDFinite) (h2 : EtPush) (h3 : EtContract) (h4 : EtStokes) :
    EtThimble := by
  intro p a ω c ha hωq hω hc hcU γ₁ γ₂ hγ hKD
  let p' : Piece := { p with U := affU a ω p.U, hU := qbar_affU ha hωq p.hU }
  have hb : HasThimble p'.int 0 1 c γ₁ γ₂ := by
    refine etThimble_base h2 h3 h4 p' (h1 _ _ p.S _ p'.hU).1 c hc (fun x hx => ?_) γ₁ γ₂ hγ
      fun s hs hsK => ?_
    · show ‖c‖ * (‖ev (affU a ω p.U) (p.q x)‖ + 1) ≤ 1 / 2
      rw [ev_affU]; exact hcU x hx
    · refine hKD (a + ω⁻¹ * s) ?_ (KD_affU p.S a hω p.U hsK)
      show mob c (ω * (a + ω⁻¹ * s - a)) ∈ closedCone γ₁ γ₂
      rwa [add_sub_cancel_left, mul_inv_cancel_left₀ hω]
  refine hb.affine ha hωq hω fun X => ?_
  show ∫ x in cube p.n, X (a + ω⁻¹ * ev (affU a ω p.U) (p.q x)) * ev p.B (p.q x) = _
  simp only [ev_affU, inv_mul_cancel_left₀ hω, add_sub_cancel]
  rfl

end SemialgMoments.K

end
