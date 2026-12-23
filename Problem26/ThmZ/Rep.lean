module

public import Problem26.ThmZ.Expansion
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Period jets and rational-analytic representations

`PeriodRep` plays the part of "period type" in Section 7 of the paper, but asks for less: instead of
a function holomorphic near `w = 0` it uses one with an asymptotic expansion to every order at `0⁺`.

* `PeriodJets F`: for every `K`, `F(w) = q(w) + O(w^K)` as `w → 0+` with `q` a polynomial with
  period coefficients.
* `PeriodRep w₀ I`: there are `D ∈ ℚ[X]`, `D ≠ 0`, and `F` real-analytic on `(0,∞)` with period
  jets at `0`, such that `D(w)·I(w) = F(w)` for `w ≥ w₀`. Closed under sums and period multiples.
* `PeriodRep.mem_of_tendsto`: if `A` is real-analytic on `(0,∞)`, `A = I` on `[w₀,∞)`,
  `PeriodRep w₀ I` and `w·A(w) → L` as `w → 0+`, then `L ∈ KZ.periodRing`.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence Filter Topology Polynomial Asymptotics Set

lemma ratCast_mem (q : ℚ) : (q : ℂ) ∈ KZ.periodRing := by
  have h : (algebraMap ℚ ℂ q) ∈ qbar := qbar.algebraMap_mem q
  have := KZ.periodRing.algebraMap_mem (⟨_, h⟩ : qbar)
  simpa using this

namespace PeriodPoly

lemma neg {p : ℂ[X]} (hp : PeriodPoly p) : PeriodPoly (-p) :=
  fun k => by rw [coeff_neg]; exact neg_mem (hp k)

lemma sub {p q : ℂ[X]} (hp : PeriodPoly p) (hq : PeriodPoly q) : PeriodPoly (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

lemma zero : PeriodPoly (0 : ℂ[X]) := fun k => by simp

lemma sum {ι : Type*} (s : Finset ι) {p : ι → ℂ[X]} (h : ∀ i ∈ s, PeriodPoly (p i)) :
    PeriodPoly (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]; exact h.1.add (ih h.2)

lemma map_rat (D : ℚ[X]) : PeriodPoly (D.map (algebraMap ℚ ℂ)) := fun k => by
  rw [coeff_map]; exact ratCast_mem _

lemma divX {p : ℂ[X]} (hp : PeriodPoly p) : PeriodPoly p.divX := fun k => by
  rw [coeff_divX]; exact hp _

end PeriodPoly

/-- Truncation below degree `K`. -/
def truncP (K : ℕ) (q : ℂ[X]) : ℂ[X] := ∑ k ∈ Finset.range K, Polynomial.C (q.coeff k) * X ^ k

lemma truncP_period {q : ℂ[X]} (hq : PeriodPoly q) (K : ℕ) : PeriodPoly (truncP K q) :=
  PeriodPoly.sum _ fun k _ => (PeriodPoly.C (hq k)).mul (PeriodPoly.X.pow k)

lemma coeff_truncP (K : ℕ) (q : ℂ[X]) {k : ℕ} (hk : k < K) : (truncP K q).coeff k = q.coeff k := by
  unfold truncP
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_range.mpr hk) h

lemma poly_isBigO_one (p : ℂ[X]) :
    (fun w : ℝ => p.eval (w : ℂ)) =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
  have : Tendsto (fun w : ℝ => p.eval (w : ℂ)) (𝓝 0) (𝓝 (p.eval ((0:ℝ) : ℂ))) :=
    ((p.continuous.comp Complex.continuous_ofReal).tendsto 0)
  exact (this.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

lemma pow_isBigO_pow {j K : ℕ} (h : K ≤ j) :
    (fun w : ℝ => (w : ℂ) ^ j) =O[𝓝[>] 0] (fun w : ℝ => w ^ K) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with w hw
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1, norm_pow,
    Real.norm_eq_abs, abs_of_pos hw.1, one_mul]
  exact pow_le_pow_of_le_one hw.1.le hw.2.le h

lemma sub_truncP_isBigO (q : ℂ[X]) (K : ℕ) :
    (fun w : ℝ => (q - truncP K q).eval (w : ℂ)) =O[𝓝[>] 0] (fun w : ℝ => w ^ K) := by
  have hdvd : X ^ K ∣ q - truncP K q := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, coeff_truncP K q hd, sub_self]
  obtain ⟨s, hs⟩ := hdvd
  have h1 : (fun w : ℝ => (q - truncP K q).eval (w : ℂ)) =
      fun w : ℝ => (w : ℂ) ^ K * s.eval (w : ℂ) := by
    funext w; rw [hs, eval_mul, eval_pow, eval_X]
  rw [h1]
  simpa using (pow_isBigO_pow (le_refl K)).mul (poly_isBigO_one s)

/-- `F = q + O(w^K)` for every `K`, with period polynomials `q`. -/
def PeriodJets (F : ℝ → ℂ) : Prop :=
  ∀ K : ℕ, ∃ q : ℂ[X], PeriodPoly q ∧
    (fun w : ℝ => F w - q.eval (w : ℂ)) =O[𝓝[>] 0] (fun w : ℝ => w ^ K)

namespace PeriodJets

variable {F G : ℝ → ℂ}

lemma congr (hF : PeriodJets F) (h : F =ᶠ[𝓝[>] 0] G) : PeriodJets G := by
  intro K
  obtain ⟨q, hq, h'⟩ := hF K
  exact ⟨q, hq, h'.congr' (h.mono fun w hw => by simp [hw]) EventuallyEq.rfl⟩

lemma add (hF : PeriodJets F) (hG : PeriodJets G) : PeriodJets (fun w => F w + G w) := by
  intro K
  obtain ⟨q, hq, h⟩ := hF K
  obtain ⟨q', hq', h'⟩ := hG K
  refine ⟨q + q', hq.add hq', ?_⟩
  have := h.add h'
  refine this.congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
  simp only [eval_add]; ring

lemma mul_poly {P : ℂ[X]} (hP : PeriodPoly P) (hF : PeriodJets F) :
    PeriodJets (fun w => P.eval (w : ℂ) * F w) := by
  intro K
  obtain ⟨q, hq, h⟩ := hF K
  refine ⟨P * q, hP.mul hq, ?_⟩
  have := (poly_isBigO_one P).mul h
  simp only [one_mul] at this
  refine this.congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
  simp only [eval_mul]; ring

lemma zero : PeriodJets (fun _ => 0) := fun K =>
  ⟨0, PeriodPoly.zero, by simpa using (isBigO_zero (fun w : ℝ => w ^ K) (𝓝[>] (0:ℝ)))⟩

lemma isBigO_one (hF : PeriodJets F) : F =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
  obtain ⟨q, _, h⟩ := hF 0
  simp only [pow_zero] at h
  have := h.add (poly_isBigO_one q)
  simpa using this

/-- Division by a polynomial with period coefficients and invertible constant term. -/
lemma div {D : ℂ[X]} (hD : PeriodPoly D) (hd : D.coeff 0 ≠ 0)
    (hdinv : (D.coeff 0)⁻¹ ∈ KZ.periodRing) (hF : PeriodJets F)
    (hDG : ∀ᶠ w : ℝ in 𝓝[>] (0:ℝ), D.eval (w : ℂ) * G w = F w) : PeriodJets G := by
  set d := D.coeff 0
  set E := D.divX
  have hE : PeriodPoly E := hD.divX
  have hDE : ∀ z : ℂ, D.eval z = z * E.eval z + d := by
    intro z
    have h := congrArg (eval z) (X_mul_divX_add D)
    rw [eval_add, eval_mul, eval_X, eval_C] at h
    exact h.symm
  -- `G` is bounded near `0+`
  have hGb : G =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
    obtain ⟨C, hC⟩ := hF.isBigO_one.bound
    have hlim : Tendsto (fun w : ℝ => ‖D.eval (w : ℂ)‖) (𝓝[>] 0) (𝓝 ‖d‖) := by
      have : Tendsto (fun w : ℝ => D.eval (w : ℂ)) (𝓝 0) (𝓝 (D.eval ((0:ℝ):ℂ))) :=
        (D.continuous.comp Complex.continuous_ofReal).tendsto 0
      have h0 : D.eval ((0:ℝ):ℂ) = d := by simp [d, coeff_zero_eq_eval_zero]
      rw [h0] at this
      exact (this.mono_left nhdsWithin_le_nhds).norm
    have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hev : ∀ᶠ w : ℝ in 𝓝[>] (0:ℝ), ‖d‖ / 2 < ‖D.eval (w : ℂ)‖ :=
      hlim.eventually (lt_mem_nhds (by linarith))
    refine IsBigO.of_bound (2 * C / ‖d‖) ?_
    filter_upwards [hC, hev, hDG] with w h1 h2 h3
    have hDw : 0 < ‖D.eval (w : ℂ)‖ := by linarith
    have : ‖G w‖ = ‖F w‖ / ‖D.eval (w : ℂ)‖ := by
      rw [← h3, norm_mul, mul_div_cancel_left₀ _ hDw.ne']
    rw [this, norm_one, mul_one] at *
    rw [div_le_div_iff₀ hDw hpos]
    have hC0 : 0 ≤ C := by
      by_contra hc
      push Not at hc
      have := (norm_nonneg (F w)).trans h1
      linarith
    nlinarith
  intro K
  induction K with
  | zero => exact ⟨0, PeriodPoly.zero, by simpa using hGb⟩
  | succ K ih =>
    obtain ⟨q, hq, h⟩ := ih
    obtain ⟨qF, hqF, hF'⟩ := hF (K+1)
    refine ⟨Polynomial.C d⁻¹ * (qF - X * E * q),
      (PeriodPoly.C hdinv).mul (hqF.sub ((PeriodPoly.X.mul hE).mul hq)), ?_⟩
    -- `w·E(w) = O(w)`
    have hwE : (fun w : ℝ => (w : ℂ) * E.eval (w : ℂ)) =O[𝓝[>] 0] (fun w : ℝ => w ^ 1) := by
      simpa using (pow_isBigO_pow (le_refl 1)).mul (poly_isBigO_one E)
    have h2 := hwE.mul h
    simp only [← pow_add] at h2
    rw [add_comm 1 K] at h2
    have h3 := (hF'.sub h2).const_mul_left d⁻¹
    refine h3.congr' ?_ EventuallyEq.rfl
    filter_upwards [hDG] with w hw
    rw [hDE] at hw
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    field_simp
    linear_combination (-1 : ℂ) * hw

end PeriodJets

/-- `D(w)·I(w) = F(w)` for `w ≥ w₀` with `D ∈ ℚ[X] ∖ 0` and `F` analytic on `(0,∞)` with period jets. -/
def PeriodRep (w₀ : ℝ) (I : ℝ → ℂ) : Prop :=
  ∃ (D : ℚ[X]) (F : ℝ → ℂ), D ≠ 0 ∧ AnalyticOnNhd ℝ F (Ioi 0) ∧ PeriodJets F ∧
    ∀ w, w₀ ≤ w → (D.map (algebraMap ℚ ℂ)).eval (w : ℂ) * I w = F w

lemma analyticOnNhd_poly (P : ℂ[X]) (s : Set ℝ) :
    AnalyticOnNhd ℝ (fun w : ℝ => P.eval (w : ℂ)) s := by
  intro w _
  have h : (fun w : ℝ => P.eval (w : ℂ)) =
      fun w : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (w : ℂ) ^ k := by
    funext w; rw [eval_eq_sum_range]
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ?_
  exact (Complex.ofRealCLM.analyticAt w).pow k

namespace PeriodRep

variable {w₀ : ℝ} {I J : ℝ → ℂ}

lemma congr (hI : PeriodRep w₀ I) (h : ∀ w, w₀ ≤ w → I w = J w) : PeriodRep w₀ J := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  exact ⟨D, F, hD, hFa, hFj, fun w hw => by rw [← h w hw]; exact hDF w hw⟩

lemma zero : PeriodRep w₀ (fun _ => 0) :=
  ⟨1, fun _ => 0, one_ne_zero, analyticOnNhd_const, PeriodJets.zero, fun w _ => by simp⟩

lemma add (hI : PeriodRep w₀ I) (hJ : PeriodRep w₀ J) : PeriodRep w₀ (fun w => I w + J w) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  obtain ⟨D', F', hD', hFa', hFj', hDF'⟩ := hJ
  refine ⟨D * D', fun w => (D'.map (algebraMap ℚ ℂ)).eval (w : ℂ) * F w +
      (D.map (algebraMap ℚ ℂ)).eval (w : ℂ) * F' w, mul_ne_zero hD hD',
    ((analyticOnNhd_poly _ _).mul hFa).add ((analyticOnNhd_poly _ _).mul hFa'),
    (hFj.mul_poly (PeriodPoly.map_rat D')).add (hFj'.mul_poly (PeriodPoly.map_rat D)),
    fun w hw => ?_⟩
  simp only [Polynomial.map_mul, eval_mul]
  rw [← hDF w hw, ← hDF' w hw]
  ring

lemma const_mul {c : ℂ} (hc : c ∈ KZ.periodRing) (hI : PeriodRep w₀ I) :
    PeriodRep w₀ (fun w => c * I w) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  refine ⟨D, fun w => (Polynomial.C c).eval (w : ℂ) * F w, hD,
    (analyticOnNhd_poly _ _).mul hFa, hFj.mul_poly (PeriodPoly.C hc), fun w hw => ?_⟩
  simp only [eval_C]
  rw [← hDF w hw]; ring

lemma sum {ι : Type*} (s : Finset ι) {I : ι → ℝ → ℂ} (h : ∀ i ∈ s, PeriodRep w₀ (I i)) :
    PeriodRep w₀ (fun w => ∑ i ∈ s, I i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

/-- **The limit of `w · A(w)` is a period** (compare the end of the proof of Theorem 6.5 in the
paper). -/
theorem mem_of_tendsto (hw₀ : 0 < w₀) (hI : PeriodRep w₀ I) {A : ℝ → ℂ}
    (hA : AnalyticOnNhd ℝ A (Ioi 0)) (hAI : ∀ w, w₀ ≤ w → A w = I w) {L : ℂ}
    (hL : Tendsto (fun w : ℝ => (w : ℂ) * A w) (𝓝[>] 0) (𝓝 L)) : L ∈ KZ.periodRing := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  set Dc := D.map (algebraMap ℚ ℂ)
  -- (a) `D·A = F` on `(0,∞)` by the identity theorem
  have hEq : EqOn (fun w : ℝ => Dc.eval (w : ℂ) * A w) F (Ioi 0) := by
    refine ((analyticOnNhd_poly Dc _).mul hA).eqOn_of_preconnected_of_eventuallyEq hFa
      (convex_Ioi 0).isPreconnected (show w₀ + 1 ∈ Ioi (0:ℝ) by simp; linarith) ?_
    filter_upwards [Ioi_mem_nhds (show w₀ < w₀ + 1 by linarith)] with w hw
    rw [hAI w (le_of_lt hw)]
    exact hDF w (le_of_lt hw)
  -- (b) `D = X^m · D₁` with `D₁(0) ≠ 0`
  obtain ⟨D₁, hfac, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD 0
  simp only [map_zero, sub_zero] at hfac hndvd
  set m := rootMultiplicity 0 D
  have h10 : D₁.coeff 0 ≠ 0 := fun h => hndvd (X_dvd_iff.mpr h)
  set D₁c := D₁.map (algebraMap ℚ ℂ)
  have hc0 : D₁c.coeff 0 = (D₁.coeff 0 : ℂ) := by simp [D₁c]
  -- (c) `G = w^m A` has period jets
  set G : ℝ → ℂ := fun w => (w : ℂ) ^ m * A w
  have hG : PeriodJets G := by
    refine PeriodJets.div (PeriodPoly.map_rat D₁) (by rw [hc0]; exact_mod_cast h10)
      (by rw [hc0, ← Rat.cast_inv]; exact ratCast_mem _) hFj ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [← hEq hw]
    simp only [Dc, G, hfac, Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul,
      eval_pow, eval_X]
    ring
  obtain ⟨q, hq, hGq⟩ := hG m
  set q' := truncP m q
  have hGq' : (fun w : ℝ => G w - q'.eval (w : ℂ)) =O[𝓝[>] 0] (fun w : ℝ => w ^ m) := by
    have := hGq.add (sub_truncP_isBigO q m)
    refine this.congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
    simp only [eval_sub]; ring
  -- (d) the polar part
  set P : ℂ[X] := ∑ k ∈ Finset.range m, Polynomial.C (q.coeff k) * X ^ (m - 1 - k)
  have hP : PeriodPoly P := PeriodPoly.sum _ fun k _ => (PeriodPoly.C (hq k)).mul (PeriodPoly.X.pow _)
  have hkey : ∀ w : ℝ, 0 < w → (w : ℂ) * A w - P.eval ((w : ℂ)⁻¹) =
      (w : ℂ) * ((w : ℂ)⁻¹) ^ m * (G w - q'.eval (w : ℂ)) := by
    intro w hw
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have hq'e : q'.eval (w : ℂ) = ∑ k ∈ Finset.range m, q.coeff k * (w : ℂ) ^ k := by
      simp [q', truncP, eval_finsetSum]
    have hPe : P.eval ((w : ℂ)⁻¹) =
        ∑ k ∈ Finset.range m, q.coeff k * ((w : ℂ)⁻¹) ^ (m - 1 - k) := by
      simp [P, eval_finsetSum]
    rw [hq'e, hPe, mul_sub, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range m, (w : ℂ) * ((w : ℂ)⁻¹) ^ m * (q.coeff k * (w : ℂ) ^ k) =
        q.coeff k * ((w : ℂ)⁻¹) ^ (m - 1 - k) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hm : m = (m - 1 - k) + (k + 1) := by omega
      rw [hm, pow_add]
      have : (m - 1 - k) + (k + 1) - 1 - k = m - 1 - k := by omega
      rw [this, pow_add]
      have h1 : (w:ℂ) * ((w:ℂ)⁻¹) ^ (k + 1) * (w:ℂ) ^ k = 1 := by
        rw [inv_pow, pow_succ]; field_simp
      linear_combination (q.coeff k * ((w:ℂ)⁻¹) ^ (m - 1 - k)) * h1
    rw [Finset.sum_congr rfl hterm]
    have h2 : (w:ℂ) ^ m * ((w:ℂ)⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
    simp only [G]
    linear_combination (-(w:ℂ) * A w) * h2
  have hexp : PeriodExpansion (fun w : ℝ => (w : ℂ) * A w) := by
    refine ⟨P, hP, ?_⟩
    obtain ⟨c, hc⟩ := hGq'.bound
    have hlim : Tendsto (fun w : ℝ => c * w) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun w : ℝ => c * w) (𝓝 0) (𝓝 (c * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hc, self_mem_nhdsWithin] with w h1 hw
    have hw' : (0:ℝ) < w := hw
    rw [hkey w hw', norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hw']
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hw' m)] at h1
    have hwm : w * (w⁻¹) ^ m * (c * w ^ m) = c * w := by
      have h2 : w ^ m * (w⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw'.ne', one_pow]
      linear_combination (c * w) * h2
    calc w * w⁻¹ ^ m * ‖G w - q'.eval (w : ℂ)‖ ≤ w * w⁻¹ ^ m * (c * w ^ m) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c * w := hwm
  exact hexp.mem_of_tendsto hL

end PeriodRep

end Problem26.ThmZ
