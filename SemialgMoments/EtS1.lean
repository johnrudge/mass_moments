module

public import SemialgMoments.Et
public import Problem26.Thimble.E2

/-!
# S1 on `Y`: the weighted asymptotic critical values are finite in number and algebraic

Proof of `EtKDFinite` (paper, Proposition 4.3), after `Problem26.S1.kd_finite`. The charts are
charts of `ℝ^{2N}` followed by the retraction `σ : O → Y`.
-/

open MeasureTheory MvPolynomial Filter Topology Set
open OAI.NumberTheory.Transcendence Problem26 Problem26.Thimble Problem26.S1 Rect Geo

@[expose] public section
noncomputable section

namespace SemialgMoments

open Problem26.Thimble.S2 (weight_nonneg weight_le continuous_weight)

/-- **One-chart lemma**, for an abstract function `f` and an abstract size `d0` of its derivative. -/
theorem chart_finite_abs {N : ℕ} {f : BoxSpace N → ℂ} {d0 : BoxSpace N → ℝ} (hd0 : ∀ w, 0 ≤ d0 w)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ w ∈ (Rect.box : Set (BoxSpace N)), ∀ i, ε ≤ w i →
      ∃ d : ℂ, HasDerivAt (fun s => bnd (f (Function.update w i s))) d (w i) ∧ ‖d‖ ≤ C * d0 w)
    (hD : Ready (fun w => tame (d0 w)))
    (hP : Ready (fun w => (bnd (f w)).re)) (hQ : Ready (fun w => (bnd (f w)).im)) :
    ∃ T : Set ℂ, T.Finite ∧ ∀ (w : ℕ → BoxSpace N) (c : ℂ), (∀ k, w k ∈ Rect.box) →
      Tendsto (fun k => d0 (w k)) atTop (𝓝 0) →
      Tendsto (fun k => f (w k)) atTop (𝓝 c) → c ∈ T := by
  classical
  obtain ⟨Ê, hÊ, hÊe⟩ := hD.gate (C := 1) fun x _ => abs_tame_le (hd0 _)
  obtain ⟨h1, hh1, hh1e⟩ := hP.gate (C := 1) fun x _ =>
    (Complex.abs_re_le_norm _).trans (norm_bnd_le _)
  obtain ⟨h2, hh2, hh2e⟩ := hQ.gate (C := 1) fun x _ =>
    (Complex.abs_im_le_norm _).trans (norm_bnd_le _)
  -- the line bounds
  have hLB : ∀ (h : BoxSpace N → ℝ) (π : ℂ →L[ℝ] ℝ), (∀ z, |π z| ≤ ‖z‖) →
      EqOn (fun w => π (bnd (f w))) h box → LineBound h Ê := by
    intro h π hπ hhe ε hε
    obtain ⟨C, hC0, hC⟩ := hl ε hε
    refine ⟨C, hC0, fun w hw i hwi => ?_⟩
    have hEw : Ê w = tame (d0 w) := (hÊe hw).symm
    refine ⟨hEw ▸ tame_lt_one (hd0 _), ?_⟩
    obtain ⟨d, hd, hdb⟩ := hC w hw i hwi
    refine ⟨π d, hasDerivAt_line_congr hhe hw i (π.hasFDerivAt.comp_hasDerivAt _ hd), ?_⟩
    rw [hEw, tame_div (hd0 _)]
    exact (hπ d).trans hdb
  have hLB1 : LineBound h1 Ê := hLB h1 Complex.reCLM (fun z => Complex.abs_re_le_norm z)
    (fun w hw => by simpa using hh1e hw)
  have hLB2 : LineBound h2 Ê := hLB h2 Complex.imCLM (fun z => Complex.abs_im_le_norm z)
    (fun w hw => by simpa using hh2e hw)
  -- the finite set
  let val : BoxSpace N → ℂ := fun x => ⟨h1 x, h2 x⟩
  let T0 : Set ℂ := range (fun g : Fin N → Bool => val (fun k => if g k then 0 else 1))
  refine ⟨bnd ⁻¹' T0, (Set.finite_range _).preimage bnd_injective.injOn, ?_⟩
  intro w c hw hDl hFl
  obtain ⟨p, hp, ψ, hψ, hlim⟩ := compact_tile.tendsto_subseq (fun k => box_tile (hw k))
  have hlim' : Tendsto (w ∘ ψ) atTop (𝓝[tile] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun k => box_tile (hw _)⟩
  -- values at `p`
  have hEp : Ê p = 0 := by
    have hA : Tendsto (fun k => Ê (w (ψ k))) atTop (𝓝 (Ê p)) :=
      (hÊ.cont p hp).tendsto.comp hlim'
    have hB : Tendsto (fun k => Ê (w (ψ k))) atTop (𝓝 0) := by
      have := (continuous_tame_at_zero.tendsto.comp hDl).comp hψ.tendsto_atTop
      simp only [tame, zero_div] at this ⊢
      refine this.congr fun k => ?_
      simp only [Function.comp_apply]
      rw [← hÊe (hw _)]
    exact tendsto_nhds_unique hA hB
  have hvp : val p = bnd c := by
    have hc : Tendsto (fun k => bnd (f (w (ψ k)))) atTop (𝓝 (bnd c)) :=
      (continuous_bnd.tendsto c).comp (hFl.comp hψ.tendsto_atTop)
    have hA1 : Tendsto (fun k => h1 (w (ψ k))) atTop (𝓝 (h1 p)) :=
      (hh1.cont p hp).tendsto.comp hlim'
    have hA2 : Tendsto (fun k => h2 (w (ψ k))) atTop (𝓝 (h2 p)) :=
      (hh2.cont p hp).tendsto.comp hlim'
    have hB1 : Tendsto (fun k => h1 (w (ψ k))) atTop (𝓝 (bnd c).re) :=
      ((Complex.continuous_re.tendsto _).comp hc).congr fun k => hh1e (hw _)
    have hB2 : Tendsto (fun k => h2 (w (ψ k))) atTop (𝓝 (bnd c).im) :=
      ((Complex.continuous_im.tendsto _).comp hc).congr fun k => hh2e (hw _)
    apply Complex.ext
    · exact tendsto_nhds_unique hA1 hB1
    · exact tendsto_nhds_unique hA2 hB2
  have hz := zero_pattern hD hÊ hÊe (fun x _ => abs_tame_le (hd0 _)) hp hEp
  have e1 := corner_eq hh1.cont hÊ.cont hLB1 hp hz
  have e2 := corner_eq hh2.cont hÊ.cont hLB2 hp hz
  show bnd c ∈ T0
  refine ⟨fun k => decide (p k = 0), ?_⟩
  rw [← hvp]
  have hcor : (fun k => if decide (p k = 0) then (0:ℝ) else 1) = corner p := by
    funext k; simp [corner]
  simp only [hcor, val, ← e1, ← e2]


namespace EtData

variable {n N : ℕ} (S : EtData n N)

/-! ## The lifted vector fields -/

lemma hasFDerivAt_σ {Z : Fin N → ℂ} (hZ : Z ∈ S.O) : HasFDerivAt S.σ (fderiv ℂ S.σ Z) Z :=
  (S.σ_diff.differentiableAt (S.open_O.mem_nhds hZ)).hasFDerivAt

/-- `dσ(v) = Σ_j v_{c j} E_j`. -/
lemma fderiv_σ_eq {Z : Fin N → ℂ} (hZ : Z ∈ S.O) (v : Fin N → ℂ) :
    fderiv ℂ S.σ Z v = ∑ j, v (S.c j) • S.E j Z := by
  classical
  have h := S.σ_fib Z hZ (v - ∑ j, v (S.c j) • Pi.single (S.c j) 1) (by
    intro i
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      S.c_inj.eq_iff]
    simp)
  rw [map_sub, sub_eq_zero, map_sum] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

lemma hasDerivAt_E {Z : Fin N → ℂ} (hZ : Z ∈ S.O) (j : Fin n) :
    HasDerivAt (fun t : ℂ => S.σ (Z + t • Pi.single (S.c j) 1)) (S.E j Z) 0 := by
  have h0 : HasDerivAt (fun t : ℂ => Z + t • (Pi.single (S.c j) 1 : Fin N → ℂ))
      (Pi.single (S.c j) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single (S.c j) 1 : Fin N → ℂ)).const_add Z
  have h1 : HasFDerivAt S.σ (fderiv ℂ S.σ Z) (Z + (0 : ℂ) • (Pi.single (S.c j) 1 : Fin N → ℂ)) := by
    simpa using S.hasFDerivAt_σ hZ
  exact h1.comp_hasDerivAt _ h0

lemma continuousOn_E (j : Fin n) : ContinuousOn (S.E j) S.O := by
  intro Z hZ
  refine ContinuousAt.continuousWithinAt ?_
  set e : Fin N → ℂ := Pi.single (S.c j) 1
  have he : ‖e‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
    by_cases hk : k = S.c j
    · subst hk; simp [e]
    · simp [e, Pi.single_eq_of_ne hk]
  obtain ⟨r', hr', hrO⟩ := Metric.isOpen_iff.mp S.open_O Z hZ
  set r := r' / 4
  have hr : 0 < r := by positivity
  have hK : Metric.closedBall Z (2 * r) ⊆ S.O := fun x hx => hrO (by
    rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; simp only [r] at hx; linarith)
  have hUC := (isCompact_closedBall Z (2 * r)).uniformContinuousOn_of_continuous
    (S.σ_diff.continuousOn.mono hK)
  rw [Metric.uniformContinuousOn_iff] at hUC
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hUC (ε / 2 * r) (by positivity)
  refine ⟨min δ r, lt_min hδ hr, fun {Z'} hZ' => ?_⟩
  have h1 : dist Z' Z < δ := hZ'.trans_le (min_le_left _ _)
  have h2 : dist Z' Z < r := hZ'.trans_le (min_le_right _ _)
  have hmem : ∀ Y, dist Y Z < r → ∀ t : ℂ, ‖t‖ ≤ r → Y + t • e ∈ Metric.closedBall Z (2 * r) := by
    intro Y hY t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : ‖t • e‖ ≤ r := by
      rw [norm_smul]; nlinarith [norm_nonneg t, norm_nonneg e]
    calc ‖Y + t • e - Z‖ = ‖(Y - Z) + t • e‖ := by congr 1; abel
      _ ≤ ‖Y - Z‖ + ‖t • e‖ := norm_add_le _ _
      _ ≤ 2 * r := by rw [dist_eq_norm] at hY; linarith
  have hZ0 : dist Z Z < r := by simpa using hr
  have hd : ∀ Y, dist Y Z < r → ∀ t : ℂ, ‖t‖ ≤ r →
      DifferentiableAt ℂ (fun t : ℂ => S.σ (Y + t • e)) t := fun Y hY t ht =>
    (S.hasFDerivAt_σ (hK (hmem Y hY t ht))).differentiableAt.comp t (by fun_prop)
  set φ : ℂ → Fin N → ℂ := fun t => S.σ (Z' + t • e) - S.σ (Z + t • e)
  have hφd : DiffContOnCl ℂ φ (Metric.ball 0 r) := by
    refine DifferentiableOn.diffContOnCl fun t ht => ?_
    have ht' : ‖t‖ ≤ r := by
      simpa using Metric.closure_ball_subset_closedBall ht
    exact ((hd Z' h2 t ht').sub (hd Z hZ0 t ht')).differentiableWithinAt
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hφd (C := ε / 2 * r)
    fun t ht => by
      have ht' : ‖t‖ ≤ r := by simpa using (mem_sphere_iff_norm.mp ht).le
      have := h _ (hmem Z' h2 t ht') _ (hmem Z hZ0 t ht') (by simpa using h1)
      rw [dist_eq_norm] at this
      exact this.le
  have hder : deriv φ 0 = S.E j Z' - S.E j Z := by
    have hZ'O : Z' ∈ S.O := hK (by rw [Metric.mem_closedBall]; linarith)
    exact ((S.hasDerivAt_E hZ'O j).sub (S.hasDerivAt_E hZ j)).deriv
  rw [hder, mul_div_assoc, div_self hr.ne', mul_one] at hb
  rw [dist_eq_norm]
  linarith

/-- `E_j` on `O`, extended by `0`. -/
def E' (j : Fin n) (Z : Fin N → ℂ) : Fin N → ℂ := by
  classical exact if Z ∈ S.O then S.E j Z else 0

lemma E'_eq {Z : Fin N → ℂ} (hZ : Z ∈ S.O) (j : Fin n) : S.E' j Z = S.E j Z := ite_eq_left hZ

lemma E_iff {Z : Fin N → ℂ} (hZ : Z ∈ S.O) (j : Fin n) (v : Fin N → ℂ) :
    S.E j Z = v ↔ ∀ k, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ‖S.σ (fun i => Z i + if i = S.c j then (t : ℂ) else 0) k - S.σ Z k - (t : ℂ) * v k‖
        ≤ ε * |t| := by
  classical
  have harg : ∀ t : ℝ, (fun i => Z i + if i = S.c j then (t : ℂ) else 0)
      = Z + (t : ℂ) • (Pi.single (S.c j) 1 : Fin N → ℂ) := fun t => by
    funext i
    by_cases hi : i = S.c j
    · subst hi; simp
    · simp [hi]
  have hE : ∀ k, HasDerivAt (fun t : ℝ => S.σ (Z + (t : ℂ) • (Pi.single (S.c j) 1 : Fin N → ℂ)) k)
      (S.E j Z k) 0 := fun k => by
    have h := hasDerivAt_pi.mp (S.hasDerivAt_E hZ j) k
    have h' : HasDerivAt (fun t : ℂ => S.σ (Z + t • (Pi.single (S.c j) 1 : Fin N → ℂ)) k)
      (S.E j Z k) ((0 : ℝ) : ℂ) := by simpa using h
    exact h'.comp_ofReal
  have key : ∀ k, HasDerivAt (fun t : ℝ => S.σ (Z + (t : ℂ) • (Pi.single (S.c j) 1 : Fin N → ℂ)) k)
      (v k) 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ‖S.σ (fun i => Z i + if i = S.c j then (t : ℂ) else 0) k - S.σ Z k - (t : ℂ) * v k‖
        ≤ ε * |t| := fun k => by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    simp only [Metric.eventually_nhds_iff, Real.dist_eq, sub_zero, Real.norm_eq_abs, harg,
      Complex.ofReal_zero, zero_smul, add_zero, Complex.real_smul, gt_iff_lt]
  constructor
  · rintro rfl k
    exact (key k).mp (hE k)
  · intro h
    funext k
    exact (hE k).unique ((key k).mpr (h k))

lemma sa_E' (j : Fin n) : SA ∅ (S.E' j) := by
  classical
  have hO := S.sa_O
  have hσ := S.sa_σ
  refine SA.of_iff (p := fun (Z : Fin N → ℂ) (v : Fin N → ℂ) =>
    (Z ∈ S.O ∧ ∀ k, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ‖S.σ (fun i => Z i + if i = S.c j then (t : ℂ) else 0) k - S.σ Z k - (t : ℂ) * v k‖
        ≤ ε * |t|) ∨ (Z ∉ S.O ∧ v = 0)) ?_ ?_
  · sadef
  · intro Z v
    by_cases hZ : Z ∈ S.O
    · simp only [hZ, true_and, not_true_eq_false, false_and, or_false, E'_eq]
      exact S.E_iff hZ j v
    · simp only [E', hZ, ite_false, false_and, false_or, not_false_eq_true, true_and]
      exact eq_comm

/-! ## The size `D` -/

/-- The value set in the definition of `D`, with a general frame `e`. -/
def Dset (U : MvPolynomial (Fin N) ℂ) (e : Fin n → Fin N → ℂ) (Z : Fin N → ℂ) : Set ℝ :=
  {t : ℝ | ∃ w : Fin n → ℂ, (∑ j, ‖w j‖ ^ 2 ≤ 1) ∧
    S3.Nn (fun k => ∑ j, (weight (Z (S.c j)) : ℂ) * w j * e j k) ≤ gr Z ∧
    t = ‖∑ j, (weight (Z (S.c j)) : ℂ) * w j * ∑ k, eval Z (pderiv k U) * e j k‖}

variable (U : MvPolynomial (Fin N) ℂ)

lemma D_eq (Z : Fin N → ℂ) : S.D U Z = sSup (S.Dset U (fun j => S.E j Z) Z) := rfl

lemma D_nonneg (Z : Fin N → ℂ) : 0 ≤ S.D U Z :=
  Real.sSup_nonneg (by rintro _ ⟨w, -, -, rfl⟩; exact norm_nonneg _)

lemma norm_le_one_of_sum {w : Fin n → ℂ} (h : ∑ j, ‖w j‖ ^ 2 ≤ 1) (j : Fin n) : ‖w j‖ ≤ 1 := by
  have := (Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans h
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp this

lemma bddAbove_Dset (e : Fin n → Fin N → ℂ) (Z : Fin N → ℂ) : BddAbove (S.Dset U e Z) := by
  refine ⟨∑ j, weight (Z (S.c j)) * ‖∑ k, eval Z (pderiv k U) * e j k‖, ?_⟩
  rintro _ ⟨w, hw, -, rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hm := weight_nonneg (Z (S.c j))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  have := norm_le_one_of_sum hw j
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  nlinarith

lemma gr_pos (Z : Fin N → ℂ) : 0 < gr Z := by
  have := S3.Nn_nonneg Z
  unfold gr; linarith

lemma Dset_nonempty (e : Fin n → Fin N → ℂ) (Z : Fin N → ℂ) : (S.Dset U e Z).Nonempty :=
  ⟨0, 0, by simp, by simpa [S3.Nn] using (gr_pos Z).le, by simp⟩

/-- Every admissible `w` bounds `D` from below. -/
lemma le_D {Z : Fin N → ℂ} {w : Fin n → ℂ} (h1 : ∑ j, ‖w j‖ ^ 2 ≤ 1)
    (h2 : S3.Nn (fun k => ∑ j, (weight (Z (S.c j)) : ℂ) * w j * S.E j Z k) ≤ gr Z) :
    ‖∑ j, (weight (Z (S.c j)) : ℂ) * w j * S.dU U j Z‖ ≤ S.D U Z :=
  le_csSup (S.bddAbove_Dset U _ Z) ⟨w, h1, h2, rfl⟩

/-- `D` on `O`, through `E'`; it is semialgebraic on `ℂ^N`. -/
def D' (Z : Fin N → ℂ) : ℝ := sSup (S.Dset U (fun j => S.E' j Z) Z)

lemma D'_eq {Z : Fin N → ℂ} (hZ : Z ∈ S.O) : S.D' U Z = S.D U Z := by
  rw [D', D_eq]; congr 2; funext j; exact S.E'_eq hZ j

lemma sa_weight : SA ∅ weight := by unfold weight; sadef

lemma qbar_pderiv {U : MvPolynomial (Fin N) ℂ} (hU : QbarCoeffs U) (k : Fin N) :
    QbarCoeffs (pderiv k U) := fun d => mem_algebraicClosure_iff.2
  (isAlgebraic_coeff_pderiv (fun d => mem_algebraicClosure_iff.1 (hU d)) k d)

lemma sa_D' {U : MvPolynomial (Fin N) ℂ} (hU : QbarCoeffs U) : SA ∅ (S.D' U) := by
  have hE := S.sa_E'
  have hdU := fun k => sa_ev (qbar_pderiv hU k)
  unfold ev at hdU
  have hw := sa_weight
  have hN := S3.sa_Nn (n := N)
  have hset : SA ∅ (fun p : (Fin N → ℂ) × ℝ => p.2 ∈ S.Dset U (fun j => S.E' j p.1) p.1) := by
    simp only [Dset, gr, mem_ofPred]
    generalize S.E' = e at hE ⊢
    sadef
  refine SA.of_iff (p := fun (Z : Fin N → ℂ) (t : ℝ) =>
    (∀ s, s ∈ S.Dset U (fun j => S.E' j Z) Z → s ≤ t) ∧
    ∀ r : ℝ, r < t → ∃ s, s ∈ S.Dset U (fun j => S.E' j Z) Z ∧ r < s) ?_ ?_
  · sadef
  · intro Z t
    have hl : IsLUB (S.Dset U (fun j => S.E' j Z) Z) (S.D' U Z) :=
      isLUB_csSup (S.Dset_nonempty U _ Z) (S.bddAbove_Dset U _ Z)
    constructor
    · rintro rfl
      exact ⟨fun s hs => hl.1 hs, fun r hr => by
        obtain ⟨s, hs, h⟩ := exists_lt_of_lt_csSup (S.Dset_nonempty U _ Z) hr
        exact ⟨s, hs, h⟩⟩
    · rintro ⟨h1, h2⟩
      refine le_antisymm (hl.2 h1) (le_of_forall_lt fun r hr => ?_)
      obtain ⟨s, hs, h⟩ := h2 r hr
      exact h.trans_le (hl.1 hs)

/-- `D` is upper semicontinuous on `O`. -/
lemma eventually_D_lt {Z : Fin N → ℂ} (hZ : Z ∈ S.O) {a : ℝ} (ha : S.D U Z < a) :
    ∀ᶠ Z' in 𝓝 Z, S.D U Z' < a := by
  by_contra hcon
  have hf : ∃ᶠ Z' in 𝓝 Z, a ≤ S.D U Z' := by
    intro h
    exact hcon (h.mono fun _ h => not_le.mp h)
  obtain ⟨z, hz, hza⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨b, hb1, hb2⟩ := exists_between ha
  have hw : ∀ k, ∃ w : Fin n → ℂ, (∑ j, ‖w j‖ ^ 2 ≤ 1) ∧
      S3.Nn (fun i => ∑ j, (weight (z k (S.c j)) : ℂ) * w j * S.E j (z k) i) ≤ gr (z k) ∧
      b ≤ ‖∑ j, (weight (z k (S.c j)) : ℂ) * w j * S.dU U j (z k)‖ := by
    intro k
    obtain ⟨_, ⟨w, h1, h2, rfl⟩, h⟩ := exists_lt_of_lt_csSup (S.Dset_nonempty U (fun j => S.E j (z k))
      (z k)) (hb2.trans_le (hza k))
    exact ⟨w, h1, h2, h.le⟩
  choose w h1 h2 h3 using hw
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℂ) 1) := isCompact_closedBall _ _
  obtain ⟨w0, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := w) fun k => by
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => norm_le_one_of_sum (h1 k) j
  have hz' : Tendsto (fun k => z (ψ k)) atTop (𝓝 Z) := hz.comp hψ.tendsto_atTop
  have hwj : ∀ j, Tendsto (fun k => w (ψ k) j) atTop (𝓝 (w0 j)) := fun j =>
    ((continuous_apply j).tendsto _).comp hlim
  have hEj : ∀ j i, Tendsto (fun k => S.E j (z (ψ k)) i) atTop (𝓝 (S.E j Z i)) := fun j i =>
    ((continuous_apply i).tendsto _).comp
      (((S.continuousOn_E j).continuousAt (S.open_O.mem_nhds hZ)).tendsto.comp hz')
  have hmj : ∀ j, Tendsto (fun k => (weight (z (ψ k) (S.c j)) : ℂ)) atTop
      (𝓝 (weight (Z (S.c j)) : ℂ)) := fun j =>
    ((show Continuous fun Z : Fin N → ℂ => (weight (Z (S.c j)) : ℂ) from
      Complex.continuous_ofReal.comp (continuous_weight.comp (continuous_apply (S.c j)))).tendsto
      Z).comp hz'
  have hpU : ∀ i, Tendsto (fun k => eval (z (ψ k)) (pderiv i U)) atTop (𝓝 (eval Z (pderiv i U))) :=
    fun i => ((MvPolynomial.continuous_eval (pderiv i U)).tendsto Z).comp hz'
  have c1 : ∑ j, ‖w0 j‖ ^ 2 ≤ 1 :=
    le_of_tendsto' (tendsto_finsetSum _ fun j _ => ((hwj j).norm.pow 2)) fun k => h1 (ψ k)
  have c2 : S3.Nn (fun i => ∑ j, (weight (Z (S.c j)) : ℂ) * w0 j * S.E j Z i) ≤ gr Z := by
    refine le_of_tendsto_of_tendsto' ((S3.continuous_Nn.tendsto _).comp (tendsto_pi_nhds.mpr
      fun i => tendsto_finsetSum _ fun j _ => ((hmj j).mul (hwj j)).mul (hEj j i)))
      (((continuous_const.add S3.continuous_Nn).tendsto Z).comp hz') fun k => h2 (ψ k)
  have c3 : b ≤ ‖∑ j, (weight (Z (S.c j)) : ℂ) * w0 j * S.dU U j Z‖ :=
    ge_of_tendsto' (tendsto_finsetSum _ fun j _ => ((hmj j).mul (hwj j)).mul
      (tendsto_finsetSum _ fun i _ => (hpU i).mul (hEj j i))).norm fun k => h3 (ψ k)
  exact absurd (c3.trans (S.le_D U c1 c2)) (not_le.mpr hb1)

/-! ## The line bound in a chart of `Y` -/

theorem chart_line {M : ℕ} {φ : BoxSpace M → Fin N → ℂ} (hφ : CoordReady φ)
    (hY : ∀ w ∈ Rect.box, φ w ∈ S.Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ w ∈ (Rect.box : Set (BoxSpace M)), ∀ i, ε ≤ w i →
      ∃ d : ℂ, HasDerivAt (fun s => bnd (ev U (φ (Function.update w i s)))) d (w i) ∧
        ‖d‖ ≤ C * S.D U (φ w) := by
  obtain ⟨C, hC0, hC⟩ := coord_line hφ hε
  set K : ℝ := C * (n + 1) + 1
  have hK : 0 < K := by positivity
  refine ⟨2 * K, by positivity, fun w hw i hwi => ?_⟩
  choose v hv hvb using hC w hw i hwi
  set Z := φ w
  have hZY : Z ∈ S.Y := hY w hw
  have hZO : Z ∈ S.O := S.Y_sub hZY
  have hline : HasDerivAt (fun s => φ (Function.update w i s)) v (w i) := hasDerivAt_pi.mpr hv
  -- `v` is tangent to `Y`
  have htan : v = ∑ j, v (S.c j) • S.E j Z := by
    rw [← S.fderiv_σ_eq hZO]
    have h1 : HasFDerivAt S.σ ((fderiv ℂ S.σ Z).restrictScalars ℝ)
        (φ (Function.update w i (w i))) := by
      rw [Function.update_eq_self]; exact (S.hasFDerivAt_σ hZO).restrictScalars ℝ
    have h2 := h1.comp_hasDerivAt (w i) hline
    refine hline.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [eventually_update_mem_box hw i] with s hs
    exact (S.σ_id _ (hY _ hs)).symm
  have hFz := ((hasPartials_poly U) (φ (Function.update w i (w i)))).restrictScalars ℝ
  have hcomp := hFz.comp_hasDerivAt (w i) hline
  obtain ⟨d, hd, hdb⟩ := bnd_hasDerivAt hcomp
  refine ⟨d, hd, hdb.trans ?_⟩
  simp only [Function.update_eq_self, ContinuousLinearMap.coe_restrictScalars',
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hm0 : ∀ j, 0 ≤ weight (Z j) := fun j => weight_nonneg _
  have hvb' : ∀ k, ‖v k‖ ≤ C * weight (Z k) := hvb
  -- the scaled vector
  set u : Fin n → ℂ := fun j => v (S.c j) / ((K * weight (Z (S.c j)) : ℝ) : ℂ)
  have hu : ∀ j, (weight (Z (S.c j)) : ℂ) * u j = v (S.c j) / (K : ℂ) := by
    intro j
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    rcases (hm0 (S.c j)).eq_or_lt with h | h
    · have : v (S.c j) = 0 := norm_le_zero_iff.mp (by simpa [← h] using hvb' (S.c j))
      simp [← h, this]
    · have h' : (weight (Z (S.c j)) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      simp only [u]; push_cast; field_simp
  have hun : ∀ j, ‖u j‖ ≤ C / K := by
    intro j
    simp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hK.le (hm0 _))]
    rcases (hm0 (S.c j)).eq_or_lt with h | h
    · rw [← h]; simp; positivity
    · rw [div_le_div_iff₀ (by positivity) hK]
      nlinarith [hvb' (S.c j)]
  have hCK : C / K ≤ 1 / (n + 1) := by
    rw [div_le_div_iff₀ hK (by positivity)]; simp only [K]; linarith
  have hCK1 : C / K ≤ 1 := hCK.trans (by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)])
  have h1 : ∑ j, ‖u j‖ ^ 2 ≤ 1 := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    calc ∑ j, ‖u j‖ ^ 2 ≤ ∑ _j : Fin n, (1 / (n + 1 : ℝ)) := Finset.sum_le_sum fun j _ => by
          have := hun j
          have h0 := norm_nonneg (u j)
          nlinarith
      _ = n * (1 / (n + 1 : ℝ)) := by simp
      _ ≤ 1 := by rw [mul_one_div, div_le_one hn]; linarith
  have hsum : (fun k => ∑ j, (weight (Z (S.c j)) : ℂ) * u j * S.E j Z k)
      = fun k => v k / (K : ℂ) := by
    funext k
    have := congrFun htan k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hu]; ring
  have h2 : S3.Nn (fun k => ∑ j, (weight (Z (S.c j)) : ℂ) * u j * S.E j Z k) ≤ gr Z := by
    rw [hsum]
    have : S3.Nn (fun k => v k / (K : ℂ)) ≤ S3.Nn Z := by
      unfold S3.Nn
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
      have a1 : ‖v k‖ ≤ C * ‖Z k‖ := (hvb' k).trans
        (mul_le_mul_of_nonneg_left (weight_le _) hC0)
      calc ‖v k‖ / K ≤ C * ‖Z k‖ / K := by gcongr
        _ = C / K * ‖Z k‖ := by ring
        _ ≤ 1 * ‖Z k‖ := by gcongr
        _ = ‖Z k‖ := one_mul _
    unfold gr; linarith
  have h3 := S.le_D U h1 h2
  have h4 : ∑ j, eval Z (pderiv j U) * v j
      = (K : ℂ) * ∑ j, (weight (Z (S.c j)) : ℂ) * u j * S.dU U j Z := by
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have : ∑ j, (weight (Z (S.c j)) : ℂ) * u j * S.dU U j Z
        = ∑ k, eval Z (pderiv k U) * (v k / (K : ℂ)) := by
      simp only [dU, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← congrFun hsum k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  rw [h4, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
  nlinarith

/-! ## Finiteness -/

/-- The functions to prepare: the indicator of `O`, the coordinates of `σ`, and the bounded forms
of `D ∘ σ` and `U ∘ σ`. -/
def fam (a : Fin 4 ⊕ Fin N ⊕ Fin N ⊕ Fin N) (y : BoxSpace (N + N)) : ℝ := by
  classical exact
  match a with
  | .inl 0 => if Zc (wide y) ∈ S.O then 1 else 0
  | .inl 1 => tame (S.D' U (S.σ (Zc (wide y))))
  | .inl 2 => (bnd (ev U (S.σ (Zc (wide y))))).re
  | .inl 3 => (bnd (ev U (S.σ (Zc (wide y))))).im
  | .inr (.inl j) => (S.σ (Zc (wide y)) j).re
  | .inr (.inr (.inl j)) => (S.σ (Zc (wide y)) j).re - 1
  | .inr (.inr (.inr j)) => (S.σ (Zc (wide y)) j).im

lemma sa_fam {U : MvPolynomial (Fin N) ℂ} (hU : QbarCoeffs U) (a) : SA ∅ (S.fam U a) := by
  classical
  have h1 : SA ∅ (fun y : BoxSpace (N + N) => Zc (wide y)) := sa_Zc.comp wide_sa
  have hσ := S.sa_σ
  have h2 : SA ∅ (fun y : BoxSpace (N + N) => S.σ (Zc (wide y))) := hσ.comp h1
  have hO := S.sa_O
  have h3 := S.sa_D' hU
  have h4 := sa_ev hU
  have h5 := sa_bnd
  have h6 := sa_tame
  rcases a with a | a | a | a
  · fin_cases a
    · change SA ∅ (fun y : BoxSpace (N + N) => if Zc (wide y) ∈ S.O then (1 : ℝ) else 0)
      sadef
    · change SA ∅ (fun y : BoxSpace (N + N) => tame (S.D' U (S.σ (Zc (wide y)))))
      sadef
    · change SA ∅ (fun y : BoxSpace (N + N) => (bnd (ev U (S.σ (Zc (wide y))))).re)
      sadef
    · change SA ∅ (fun y : BoxSpace (N + N) => (bnd (ev U (S.σ (Zc (wide y))))).im)
      sadef
  · change SA ∅ (fun y : BoxSpace (N + N) => (S.σ (Zc (wide y)) a).re)
    sadef
  · change SA ∅ (fun y : BoxSpace (N + N) => (S.σ (Zc (wide y)) a).re - 1)
    sadef
  · change SA ∅ (fun y : BoxSpace (N + N) => (S.σ (Zc (wide y)) a).im)
    sadef

theorem kd_finite {U : MvPolynomial (Fin N) ℂ} (hU : QbarCoeffs U) : (S.KD U).Finite := by
  classical
  obtain ⟨ι, _, τ, hcov, hτ⟩ := Rect.complete (N + N) (S.fam U) (S.sa_fam hU)
  let φ : ι → BoxSpace (N + N) → Fin N → ℂ := fun i w => S.σ (Zc (wide (τ i w)))
  have hch : ∀ i, ∃ T : Set ℂ, T.Finite ∧ ((∃ w ∈ Rect.box, Zc (wide (τ i w)) ∈ S.O) →
      ∀ (w : ℕ → BoxSpace (N + N)) (c : ℂ), (∀ k, w k ∈ Rect.box) →
      Tendsto (fun k => S.D U (φ i (w k))) atTop (𝓝 0) →
      Tendsto (fun k => ev U (φ i (w k))) atTop (𝓝 c) → c ∈ T) := by
    intro i
    by_cases hi : ∃ w ∈ Rect.box, Zc (wide (τ i w)) ∈ S.O
    · have hall : ∀ w ∈ Rect.box, Zc (wide (τ i w)) ∈ S.O := by
        obtain ⟨w0, hw0, h0⟩ := hi
        rcases (hτ i).2 (.inl 0) with h | ⟨d, u, hu, hun, he⟩
        · have := h w0 hw0
          simp [fam, h0] at this
        · intro w hw
          by_contra hn
          have h1 := he w hw
          simp only [fam, Function.comp_apply, hn, ite_false] at h1
          exact mul_ne_zero (Finset.prod_pos fun k _ => zpow_pos (box_pos hw k) _).ne'
            (hun w (box_tile hw)) h1.symm
      have hY : ∀ w ∈ Rect.box, φ i w ∈ S.Y := fun w hw => S.σ_mem _ (hall w hw)
      have hφ : CoordReady (φ i) := ⟨fun j => (hτ i).2 (.inr (.inl j)),
        fun j => (hτ i).2 (.inr (.inr (.inl j))), fun j => (hτ i).2 (.inr (.inr (.inr j)))⟩
      obtain ⟨T, hT, h⟩ := chart_finite_abs (f := fun w => ev U (φ i w))
        (d0 := fun w => S.D U (φ i w)) (fun w => S.D_nonneg U _)
        (fun ε hε => S.chart_line U hφ hY hε)
        (((hτ i).2 (.inl 1)).congr fun w hw => by
          simp only [fam, Function.comp_apply, φ]
          rw [S.D'_eq U (S.Y_sub (hY w hw))]) ((hτ i).2 (.inl 2)) ((hτ i).2 (.inl 3))
      exact ⟨T, hT, fun _ => h⟩
    · exact ⟨∅, finite_empty, fun h => (hi h).elim⟩
  choose T hTfin hT using hch
  refine (Set.finite_iUnion hTfin).subset ?_
  intro c ⟨z, hzY, hzD, hzF⟩
  by_contra hc
  simp only [mem_iUnion, not_exists] at hc
  have hex : ∀ i, ∃ η > 0, ∀ w ∈ (Rect.box : Set (BoxSpace (N + N))),
      ¬ (Zc (wide (τ i w)) ∈ S.O ∧ S.D U (φ i w) < η ∧ ‖ev U (φ i w) - c‖ < η) := by
    intro i
    by_contra h
    push Not at h
    choose w hw hwO hwD hwF using fun k : ℕ => h (1 / ((k:ℝ) + 1)) Nat.one_div_pos_of_nat
    refine hc i (hT i ⟨w 0, hw 0, hwO 0⟩ w c hw ?_ ?_)
    · exact squeeze_zero (fun k => S.D_nonneg U _) (fun k => (hwD k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => (hwF k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
  choose η hη0 hη using hex
  obtain ⟨e, he, he0⟩ : ∃ e, (∀ i, e < η i) ∧ 0 < e := by
    have h1 : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, e < η i :=
      Filter.eventually_all.mpr fun i => (eventually_lt_nhds (hη0 i)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨e, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨e, h1, h2⟩
  have hev : ∀ᶠ k in atTop, S.D U (z k) < e ∧ ‖ev U (z k) - c‖ < e := by
    have h1 := (tendsto_order.mp hzD).2 e he0
    have h3 := (tendsto_order.mp (tendsto_iff_norm_sub_tendsto_zero.mp hzF)).2 e he0
    exact h1.and h3
  obtain ⟨k, hk1, hk2⟩ := hev.exists
  obtain ⟨x, hx⟩ := Zc_surj (z k)
  obtain ⟨y, hy, hyx⟩ : x ∈ wide '' Rect.box := by rw [wide_image]; trivial
  have hzO : z k ∈ S.O := S.Y_sub (hzY k)
  have hZy : Zc (wide y) = z k := by rw [hyx, hx]
  have hZc : Tendsto (fun y => Zc (wide y)) (𝓝 y) (𝓝 (z k)) := by
    have : ContinuousAt (fun y => Zc (wide y)) y := continuous_Zc.continuousAt.comp
      (wide_smooth.continuousOn.continuousAt (open_box.mem_nhds hy))
    simpa [ContinuousAt, hZy] using this
  have hσc : Tendsto S.σ (𝓝 (z k)) (𝓝 (z k)) := by
    have := (S.hasFDerivAt_σ hzO).continuousAt.tendsto
    rwa [S.σ_id _ (hzY k)] at this
  have hV : ∀ᶠ y' in 𝓝 y, Zc (wide y') ∈ S.O ∧ S.D U (S.σ (Zc (wide y'))) < e ∧
      ‖ev U (S.σ (Zc (wide y'))) - c‖ < e := by
    refine (hZc.eventually (S.open_O.mem_nhds hzO)).and (((hσc.comp hZc).eventually
      (S.eventually_D_lt U hzO hk1)).and ?_)
    have hcU : Continuous fun Z => ‖ev U Z - c‖ :=
      ((MvPolynomial.continuous_eval U).sub continuous_const).norm
    exact ((hcU.tendsto (z k)).comp (hσc.comp hZc)).eventually (eventually_lt_nhds hk2)
  obtain ⟨y', hy'V, hy'U⟩ := mem_closure_iff_nhds.mp (hcov.dense hy) _ hV
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp hy'U
  exact hη i w hw ⟨hy'V.1, hy'V.2.1.trans (he i), hy'V.2.2.trans (he i)⟩

/-! ## Algebraicity -/

lemma mem_KD_iff (a : ℂ) : a ∈ S.KD U ↔
    ∀ ε : ℝ, 0 < ε → ∃ Z, Z ∈ S.Y ∧ S.D' U Z < ε ∧ ‖ev U Z - a‖ < ε := by
  constructor
  · rintro ⟨z, hzY, hzD, hzF⟩ ε hε
    have h1 := (tendsto_order.mp hzD).2 ε hε
    have h3 := (tendsto_order.mp (tendsto_iff_norm_sub_tendsto_zero.mp hzF)).2 ε hε
    obtain ⟨k, hk1, hk2⟩ := (h1.and h3).exists
    exact ⟨z k, hzY k, by rwa [S.D'_eq U (S.Y_sub (hzY k))], hk2⟩
  · intro h
    choose z hzY hzD hzF using fun k : ℕ => h (1 / ((k:ℝ) + 1)) Nat.one_div_pos_of_nat
    refine ⟨z, hzY, ?_, ?_⟩
    · refine squeeze_zero (fun k => S.D_nonneg U _) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [← S.D'_eq U (S.Y_sub (hzY k))]
      exact (hzD k).le
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => (hzF k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat

lemma sa_KD {U : MvPolynomial (Fin N) ℂ} (hU : QbarCoeffs U) : SA ∅ (fun a => a ∈ S.KD U) := by
  have h1 := S.sa_D' hU
  have h2 := S.sa_Y
  have h3 := sa_ev hU
  simp only [mem_KD_iff]
  sadef

end EtData

/-- **S1 on `Y`** (paper, Proposition 4.3). -/
theorem etKDFinite : EtKDFinite := fun _ _ S _ hU =>
  ⟨S.kd_finite hU, fun _ ha => mem_algebraicClosure_iff.2
    (SA.const_complex_empty_iff.mp ((S.sa_KD hU).const_of_finite (S.kd_finite hU) ha))⟩

end SemialgMoments

end
