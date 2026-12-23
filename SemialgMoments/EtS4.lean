module

public import SemialgMoments.Et
public import Problem26.S4.Bridge

/-!
# S4 on `Y`: Stokes (paper, proof of Theorem 4.2)

As in `Problem26/S4/Bridge.lean`: rescale time, realify `Z = (U∘Q, Q) ∈ ℂ^{N+1}`, take the
coefficient `a = X(z₀) B(z₁, …, z_N)` and the covectors `dz_{c j}`. Along `Y` the differentials of
`U∘Q` and `B∘Q` are combinations of the `dQ_{c j}` (`fderiv_ev_tan`), so only `∂̄X dŪ` survives.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open Set MeasureTheory Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence Geo
open Problem26 Problem26.Thimble Problem26.S4
open scoped ContDiff

variable {n N : ℕ}

lemma etJac_Rs {T : ℝ} (hT : 0 < T) (c : Fin n → Fin N) (U : MvPolynomial (Fin N) ℂ)
    (P : (Fin (n + 1) → ℝ) → (Fin N → ℂ)) (v : Fin (n + 1) → ℝ) :
    etJac c U (fun w => P (Rs T w)) v = T * etJac c U P (Rs T v) := by
  unfold etJac
  rw [← prod_sc T, ← Matrix.det_mul_row]
  congr 1
  ext i k
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Matrix.of_apply, Fin.cases_zero]
    exact fderiv_comp_Rs hT (fun w => (starRingEnd ℂ) (ev U (P w))) v k
  · simp only [Matrix.of_apply, Fin.cases_succ]
    exact fderiv_comp_Rs hT (fun w => P w (c j)) v k

/-- A tangent vector of `Y` is determined by its base coordinates. -/
lemma EtData.tangent (S : EtData n N) {x w : Fin N → ℂ} (hx : x ∈ S.O)
    (hw : fderiv ℂ S.σ x w = w) : w = ∑ j, w (S.c j) • S.E j x := by
  have h := S.σ_fib x hx (w - ∑ j, w (S.c j) • Pi.single (S.c j) 1) (fun i => by
    simp [Finset.sum_apply, Pi.single_apply, S.c_inj.eq_iff])
  rw [map_sub, sub_eq_zero, hw, map_sum] at h
  simpa [EtData.E] using h

/-- Along `Y`, the differential of a holomorphic function is a combination of the `dz_{c j}`. -/
lemma fderiv_comp_tan (S : EtData n N) {g : (Fin N → ℂ) → ℂ} (hg : Differentiable ℂ g)
    {Q : (Fin (n + 1) → ℝ) → (Fin N → ℂ)} {v : Fin (n + 1) → ℝ} (hQ : DifferentiableAt ℝ Q v)
    (hY : ∀ᶠ u in 𝓝 v, Q u ∈ S.Y) (e : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun w => g (Q w)) v e =
      ∑ j, fderiv ℂ g (Q v) (S.E j (Q v)) * fderiv ℝ (fun w => Q w (S.c j)) v e := by
  have hO : Q v ∈ S.O := S.Y_sub hY.self_of_nhds
  have hσ := (S.σ_diff.differentiableAt (S.open_O.mem_nhds hO)).hasFDerivAt.restrictScalars ℝ
  have h1 := hσ.comp v hQ.hasFDerivAt
  have h2 : S.σ ∘ Q =ᶠ[𝓝 v] Q := by filter_upwards [hY] with u hu using S.σ_id _ hu
  have h3 : fderiv ℂ S.σ (Q v) (fderiv ℝ Q v e) = fderiv ℝ Q v e := by
    have := h1.fderiv
    rw [h2.fderiv_eq] at this
    exact (DFunLike.congr_fun this e).symm
  have h4 := S.tangent hO h3
  have h := ((hg (Q v)).hasFDerivAt.restrictScalars ℝ).comp v hQ.hasFDerivAt
  rw [show (fun w => g (Q w)) = g ∘ Q from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  conv_lhs => rw [h4]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, fderiv_pi_apply' hQ]

/-! ### Realification -/

/-- `Z = (U ∘ Q, Q)`. -/
def Ze (U : MvPolynomial (Fin N) ℂ) (Q : (Fin (n + 1) → ℝ) → (Fin N → ℂ))
    (v : Fin (n + 1) → ℝ) : Fin (N + 1) → ℂ := Fin.cons (ev U (Q v)) (Q v)

/-- The realified map. -/
def Φe (U : MvPolynomial (Fin N) ℂ) (Q : (Fin (n + 1) → ℝ) → (Fin N → ℂ))
    (v : Fin (n + 1) → ℝ) : Fin ((N + 1) + (N + 1)) → ℝ := realify (Ze U Q v)

/-- Coefficient `a = X(z₀) B(z₁, …, z_N)`. -/
def ae' (B : MvPolynomial (Fin N) ℂ) (X : ℂ → ℂ) : (Fin ((N + 1) + (N + 1)) → ℝ) → ℂ :=
  fun w => X (Ec (N + 1) 0 w) * ev B (fun i => Ec (N + 1) i.succ w)

/-- Covectors `dz_{c j}`. -/
def ℓe (c : Fin n → Fin N) : Fin n → ((Fin ((N + 1) + (N + 1)) → ℝ) →L[ℝ] ℂ) :=
  fun j => Ec (N + 1) (c j).succ

/-- Covectors realising the rows of `etJac`. -/
def Le (c : Fin n → Fin N) : Fin (n + 1) → ((Fin ((N + 1) + (N + 1)) → ℝ) →L[ℝ] ℂ) :=
  Fin.cons (Complex.conjCLE.toContinuousLinearMap.comp (Ec (N + 1) 0)) (ℓe c)

variable {U B : MvPolynomial (Fin N) ℂ} {Q : (Fin (n + 1) → ℝ) → (Fin N → ℂ)} {X : ℂ → ℂ}

lemma Ec_Φe (i : Fin (N + 1)) : (fun v => Ec (N + 1) i (Φe U Q v)) = fun v => Ze U Q v i :=
  funext fun v => Ec_realify _ i

lemma ae'_Φe (v : Fin (n + 1) → ℝ) : ae' B X (Φe U Q v) = X (ev U (Q v)) * ev B (Q v) := by
  simp only [ae', Φe, Ec_realify]; rfl

lemma diff_Ze {v : Fin (n + 1) → ℝ} (hΦ : DifferentiableAt ℝ (Φe U Q) v) (i : Fin (N + 1)) :
    DifferentiableAt ℝ (fun w => Ze U Q w i) v := by
  rw [← Ec_Φe]; exact (Ec _ i).differentiableAt.comp v hΦ

lemma Ec_fderiv_Φe {v : Fin (n + 1) → ℝ} (hΦ : DifferentiableAt ℝ (Φe U Q) v) (i : Fin (N + 1))
    (e : Fin (n + 1) → ℝ) :
    Ec (N + 1) i (fderiv ℝ (Φe U Q) v e) = fderiv ℝ (fun w => Ze U Q w i) v e := by
  rw [← Ec_Φe, show (fun v => Ec (N + 1) i (Φe U Q v)) = Ec (N + 1) i ∘ Φe U Q from rfl,
    ((Ec _ i).hasFDerivAt.comp v hΦ.hasFDerivAt).fderiv]
  rfl

lemma etJac_eq_covdet (c : Fin n → Fin N) {v : Fin (n + 1) → ℝ}
    (hΦ : DifferentiableAt ℝ (Φe U Q) v) :
    etJac c U Q v = (Matrix.of fun k i => Le c i (fderiv ℝ (Φe U Q) v (Pi.single k 1))).det := by
  rw [← Matrix.det_transpose]
  unfold etJac
  congr 1
  ext i k
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, Fin.cases_zero]
    have h0 : DifferentiableAt ℝ (fun w => ev U (Q w)) v := by simpa [Ze] using diff_Ze hΦ 0
    rw [fderiv_conj h0]
    change _ = (starRingEnd ℂ) (Ec (N + 1) 0 _)
    rw [Ec_fderiv_Φe hΦ]
    rfl
  · rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, Fin.cases_succ]
    change _ = Ec (N + 1) (c j).succ _
    rw [Ec_fderiv_Φe hΦ]
    rfl

lemma contDiff_ev (B : MvPolynomial (Fin N) ℂ) : ContDiff ℝ ∞ (fun z : Fin N → ℂ => ev B z) := by
  induction B using MvPolynomial.induction_on with
  | C a => simpa [ev] using contDiff_const
  | add p q hp hq =>
    simp only [ev, map_add] at hp hq ⊢
    exact hp.add hq
  | mul_X p i hp =>
    simp only [ev, map_mul, MvPolynomial.eval_X] at hp ⊢
    exact hp.mul (contDiff_apply ℝ ℂ i)

lemma contDiff_ae' (B : MvPolynomial (Fin N) ℂ) (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (ae' B X) :=
  (hX.comp (Ec (N + 1) 0).contDiff).mul
    ((contDiff_ev B).comp (contDiff_pi.mpr fun i => (Ec (N + 1) i.succ).contDiff))

/-- **Pointwise identity.** -/
lemma tintC_eq_etJac (S : EtData n N) (hX : ContDiff ℝ ∞ X) {v : Fin (n + 1) → ℝ}
    (hΦ : DifferentiableAt ℝ (Φe U Q) v) (hY : ∀ᶠ u in 𝓝 v, Q u ∈ S.Y) :
    TintC (Φe U Q) (ae' B X) (ℓe S.c) v =
      dbar X (ev U (Q v)) * (ev B (Q v) * etJac S.c U Q v) := by
  have hQj : ∀ j, DifferentiableAt ℝ (fun w => Q w j) v := fun j => by
    simpa [Ze] using diff_Ze hΦ j.succ
  have hQ : DifferentiableAt ℝ Q v := differentiableAt_pi.mpr hQj
  have h0 : DifferentiableAt ℝ (fun w => ev U (Q w)) v := by simpa [Ze] using diff_Ze hΦ 0
  have hB0 : DifferentiableAt ℝ (fun w => ev B (Q w)) v :=
    ((contDiff_ev B).differentiable (by simp) (Q v)).comp v hQ
  have hXd : Differentiable ℝ X := hX.differentiable (by simp)
  set A := (fderiv ℝ X (ev U (Q v)) 1 - Complex.I * fderiv ℝ X (ev U (Q v)) Complex.I) / 2
  set D := dbar X (ev U (Q v))
  set cU : Fin n → ℂ := fun j => fderiv ℂ (fun z => ev U z) (Q v) (S.E j (Q v))
  set cB : Fin n → ℂ := fun j => fderiv ℂ (fun z => ev B z) (Q v) (S.E j (Q v))
  have ha : ∀ e, fderiv ℝ (ae' B X) (Φe U Q v) (fderiv ℝ (Φe U Q) v e) =
      (∑ j, (ev B (Q v) * A * cU j + X (ev U (Q v)) * cB j) *
        fderiv ℝ (fun w => Q w (S.c j)) v e) +
      ev B (Q v) * D * fderiv ℝ (fun w => (starRingEnd ℂ) (ev U (Q w))) v e := by
    intro e
    have h1 := (((contDiff_ae' B hX).differentiable (by simp) (Φe U Q v)).hasFDerivAt.comp v
      hΦ.hasFDerivAt).fderiv
    rw [← ContinuousLinearMap.comp_apply, ← h1,
      show ae' B X ∘ Φe U Q = fun v => X (ev U (Q v)) * ev B (Q v) from funext ae'_Φe]
    have h2 : HasFDerivAt (fun v => X (ev U (Q v)))
        ((fderiv ℝ X (ev U (Q v))).comp (fderiv ℝ (fun w => ev U (Q w)) v)) v :=
      (hXd _).hasFDerivAt.comp v h0.hasFDerivAt
    have h3 : HasFDerivAt (fun v => X (ev U (Q v)) * ev B (Q v)) _ v := h2.mul hB0.hasFDerivAt
    rw [h3.fderiv]
    simp only [_root_.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [wirtinger, ← fderiv_conj h0, fderiv_comp_tan S (Problem26.S4.differentiable_ev U) hQ hY,
      fderiv_comp_tan S (Problem26.S4.differentiable_ev B) hQ hY]
    have e1 : ∑ j, (ev B (Q v) * A * cU j + X (ev U (Q v)) * cB j) *
          fderiv ℝ (fun w => Q w (S.c j)) v e =
        ev B (Q v) * A * ∑ j, cU j * fderiv ℝ (fun w => Q w (S.c j)) v e +
          X (ev U (Q v)) * ∑ j, cB j * fderiv ℝ (fun w => Q w (S.c j)) v e := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    ring
  set JM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i k =>
    (Fin.cases (fderiv ℝ (fun w => (starRingEnd ℂ) (ev U (Q w))) v)
      (fun j => fderiv ℝ (fun w => Q w (S.c j)) v) i : (Fin (n + 1) → ℝ) →L[ℝ] ℂ) (Pi.single k 1)
    with hJM
  have hjac : etJac S.c U Q v = JM.det := rfl
  have hT : TintC (Φe U Q) (ae' B X) (ℓe S.c) v =
      (JM.updateRow 0 (∑ j, (ev B (Q v) * A * cU j + X (ev U (Q v)) * cB j) • JM j.succ +
        (ev B (Q v) * D) • JM 0)).det := by
    rw [TintC, ← Matrix.det_transpose]
    congr 1
    ext i k
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Matrix.transpose_apply, Matrix.of_apply, Fin.cons_zero, Matrix.updateRow_self, ha]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hJM, Matrix.of_apply,
        Fin.cases_succ, Fin.cases_zero]
    · rw [Matrix.transpose_apply, Matrix.of_apply, Fin.cons_succ,
        Matrix.updateRow_ne (Fin.succ_ne_zero j)]
      change Ec (N + 1) (S.c j).succ _ = _
      rw [Ec_fderiv_Φe hΦ]
      rfl
  rw [hT, hjac, det_updateRow0]
  ring

/-- Face integrand. -/
lemma fintC_eq_etFace (c : Fin n → Fin N) {i : Fin (n + 1)} {ε : ℝ} {y : Fin n → ℝ}
    (hd : DifferentiableAt ℝ (Φe U Q ∘ face i ε) y) :
    FintC (Φe U Q) (ae' B X) (ℓe c) i ε y =
      X (ev U (Q (face i ε y))) * ev B (Q (face i ε y)) *
      (Matrix.of fun j k => fderiv ℝ (fun y => Q (face i ε y) (c j)) y (Pi.single k 1)).det := by
  rw [FintC, ← Matrix.det_transpose]
  congr 1
  · exact ae'_Φe _
  · congr 1
    ext j k
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
    change Ec (N + 1) (c j).succ _ = _
    have hc : (fun y => Q (face i ε y) (c j)) =
        Ec (N + 1) (c j).succ ∘ (Φe U Q ∘ face i ε) := by
      funext y
      change _ = Ec (N + 1) (c j).succ (realify _)
      rw [Ec_realify]
      rfl
    rw [hc, ((Ec _ _).hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
    rfl

lemma sa_Φe (hU : QbarCoeffs U) (hQ : SA ∅ Q) : SA ∅ (Φe U Q) := by
  have hZ : ∀ i, SA ∅ (fun v => Ze U Q v i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show SA ∅ (fun v => ev U (Q v))
      exact (sa_ev' hU).comp hQ
    · show SA ∅ (fun v => Q v j)
      exact hQ.app j
  refine SA.pi_iff.mpr fun m => Fin.addCases (fun i => ?_) (fun i => ?_) m
  · simp only [Φe, realify, Fin.append_left]
    exact (hZ i).re
  · simp only [Φe, realify, Fin.append_right]
    exact (hZ i).im

lemma continuousOn_Φe (U : MvPolynomial (Fin N) ℂ)
    (hQ : ContinuousOn Q (Cube (n + 1))) : ContinuousOn (Φe U Q) (Cube (n + 1)) := by
  have hZ : ∀ i, ContinuousOn (fun v => Ze U Q v i) (Cube (n + 1)) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show ContinuousOn (fun v => ev U (Q v)) _
      exact (MvPolynomial.continuous_eval U).comp_continuousOn hQ
    · show ContinuousOn (fun v => Q v j) _
      exact (continuous_apply j).comp_continuousOn hQ
  refine continuousOn_pi.mpr fun m => Fin.addCases (fun i => ?_) (fun i => ?_) m
  · simp only [Φe, realify, Fin.append_left]
    exact Complex.continuous_re.comp_continuousOn (hZ i)
  · simp only [Φe, realify, Fin.append_right]
    exact Complex.continuous_im.comp_continuousOn (hZ i)

/-- **S4 on `Y`.** -/
theorem etStokes : EtStokes := by
  intro n N S U B hU hB T P hT hsa hcont hPY hside
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hT0 : ((T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT'.ne'
  set Q : (Fin (n + 1) → ℝ) → (Fin N → ℂ) := fun w => P (Rs T w) with hQdef
  have hmaps : MapsTo (Rs (n := n) T) (Cube (n + 1)) (box n T) := fun v hv => by
    rw [← Rs_image hT']; exact mem_image_of_mem _ hv
  have hQsa : SA ∅ Q := hsa.comp (sa_Rs T)
  have hQc : ContinuousOn Q (Cube (n + 1)) := hcont.comp (Rs T).continuous.continuousOn hmaps
  have hQY : ∀ v ∈ OCube (n + 1), ∀ᶠ u in 𝓝 v, Q u ∈ S.Y := fun v hv => by
    filter_upwards [(isOpen_oCube (n + 1)).mem_nhds hv] with u hu
      using hPY _ (hmaps (oCube_subset _ hu))
  have hΦsa := sa_Φe hU hQsa
  have hΦc := continuousOn_Φe U hQc
  have hFT : FaceTame (Φe U Q) := goodClass_sac.faceTame ⟨hΦsa, hΦc⟩
  have hdiff := hFT.1.2.some.ae_diff
  have hJQ : IntegrableOn (etJac S.c U Q) (Cube (n + 1)) := by
    refine (integrableOn_covdet hFT.1 (Le S.c)).congr_fun_ae ?_
    filter_upwards [hdiff] with v hv using (etJac_eq_covdet S.c hv).symm
  have hjacRs : ∀ v, etJac S.c U P (Rs T v) = ((T : ℝ) : ℂ)⁻¹ * etJac S.c U Q v := fun v => by
    rw [hQdef, etJac_Rs hT' S.c U P v, ← mul_assoc, inv_mul_cancel₀ hT0, one_mul]
  refine ⟨(integrableOn_box hT' _).mpr ?_, fun X hX _ => ?_⟩
  · have h1 : IntegrableOn (fun v => ((T : ℝ) : ℂ)⁻¹ * etJac S.c U Q v) (Cube (n + 1)) :=
      hJQ.const_mul _
    exact h1.congr_fun (fun v _ => (hjacRs v).symm) measurableSet_Icc
  · have key := stokesSA_cov hΦsa hΦc (contDiff_ae' B hX) (ℓe S.c)
    rw [integral_box hT']
    have e1 : ((T : ℝ) : ℂ) * ∫ v in Cube (n + 1),
          dbar X (ev U (P (Rs T v))) * (ev B (P (Rs T v)) * etJac S.c U P (Rs T v)) =
        ∫ v in Cube (n + 1), TintC (Φe U Q) (ae' B X) (ℓe S.c) v := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hdiff, ae_oCube (n + 1)] with v hv hvO
      rw [tintC_eq_etJac S hX hv (hQY v hvO), hjacRs]
      field_simp
      try ring
    change ((T : ℝ) : ℂ) * ∫ v in Cube (n + 1), _ = _
    rw [e1, key, bdry, Fin.sum_univ_succ]
    have hsideQ : ∀ m : Fin n, ∀ ε ∈ ({0, 1} : Set ℝ), ∀ y ∈ S4.Cube n,
        (fun u j => Q u (S.c j)) (face m.succ ε y) m = ε := by
      intro m ε hε y hy
      have hε' : ε ∈ Icc (0 : ℝ) 1 := by rcases hε with rfl | rfl <;> simp
      have hu := hmaps (face_mem_cube (i := m.succ) hε' hy)
      have hu1 : Rs T (face m.succ ε y) m.succ = ε := by
        rw [Rs_apply]
        simp [sc, face]
      have := hside _ hu m (by rcases hε with rfl | rfl <;> simp [hu1])
      rw [hu1] at this
      exact this
    have hsideI : ∀ m : Fin n, ∀ ε ∈ ({0, 1} : Set ℝ),
        ∫ y in Cube n, FintC (Φe U Q) (ae' B X) (ℓe S.c) m.succ ε y = 0 := by
      intro m ε hε
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(hFT.2 m.succ ε hε).2.some.ae_diff, ae_oCube n] with y hy hyO
      rw [fintC_eq_etFace S.c hy, det_side_zero (Q := fun u j => Q u (S.c j)) (hsideQ m ε hε) hyO,
        mul_zero]
      rfl
    have htime : ∀ ε ∈ ({0, 1} : Set ℝ),
        ∫ y in Cube n, FintC (Φe U Q) (ae' B X) (ℓe S.c) 0 ε y =
          ∫ x in cube n, X (ev U (P (Fin.cons ((T : ℝ) * ε) x))) *
            ev B (P (Fin.cons ((T : ℝ) * ε) x)) * etFaceDet S.c P ((T : ℝ) * ε) x := by
      intro ε hε
      refine integral_congr_ae ?_
      filter_upwards [(hFT.2 0 ε hε).2.some.ae_diff] with y hy
      rw [fintC_eq_etFace S.c hy]
      have hQf : ∀ y, Q (face 0 ε y) = P (Fin.cons ((T : ℝ) * ε) y) := fun y =>
        congrArg P (Rs_face0 (T : ℝ) ε y)
      simp only [hQf]
      rfl
    rw [Finset.sum_eq_zero fun m _ => by
      rw [hsideI m 1 (by simp), hsideI m 0 (by simp), sub_zero, mul_zero]]
    rw [htime 1 (by simp), htime 0 (by simp)]
    simp

end SemialgMoments
