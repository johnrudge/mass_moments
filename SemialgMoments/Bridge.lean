module

public import SemialgMoments.Defs
public import SemialgMoments.Region
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Polynomial.Basic
public import Problem26.ThmZ.Main
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Subgraph
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring

/-!
# From semialgebraic pairs to one bounded pair

* `semialgFun_iff`: `SemialgFun f ↔ SA ∅ f`.
* `ess_bounded`: if `f^m g` is integrable for all `m`, then `f` is bounded a.e. on `{g ≠ 0}`.
* `SemialgPair.exists_nice`: every semialgebraic pair has the value distribution of one
  nice pair.
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedVariables false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Semialgebraic sets and functions -/

theorem semialgSet_iff {n : ℕ} {A : Set (Fin n → ℝ)} :
    SemialgSet A ↔ Geo.SA ∅ (fun x => x ∈ A) := by
  constructor
  · rintro ⟨region, rfl⟩
    have h := (OAI.NumberTheory.Transcendence.KZ.Presentation.mk region 0 1).sa_domain
    rw [← P26ThmZBridge.domain_eq] at h
    exact h
  · intro h
    obtain ⟨P, hP, -, -⟩ := OAI.NumberTheory.Transcendence.KZ.exists_presentation (s := A)
      (h.qf_empty _) 0 1
    exact ⟨P.region, by rw [P26ThmZBridge.domain_eq, hP]⟩

theorem semialgFun_iff {n : ℕ} {f : (Fin n → ℝ) → ℂ} : SemialgFun f ↔ Geo.SA ∅ f := by
  unfold SemialgFun
  rw [semialgSet_iff]
  constructor
  · intro h
    rw [Geo.SA.graph_iff]
    let T : (Fin n → ℝ) × ℂ → (Fin (n + 2) → ℝ) := fun p =>
      Fin.append p.1 ![p.2.re, p.2.im]
    have hT : Geo.SA ∅ T := by
      refine Geo.SA.pi fun i => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]; sadef
      · simp only [Fin.append_right]
        fin_cases i
        · simp; sadef
        · simp; sadef
    have h2 := h.comp hT
    refine h2.congr fun p => ?_
    simp [T, Complex.ext_iff, eq_comm]
  · intro h
    have h1 : Geo.SA ∅ (fun y : Fin (n + 2) → ℝ => f fun i => y (Fin.castAdd 2 i)) :=
      h.comp (Geo.SA.pi fun i => Geo.SA.self.app _)
    simp only [mem_ofPred_eq]
    sadef

/-! ## Polynomial lower bounds at infinity -/

theorem sa_lower (Q : ℝ → ℝ → Prop) (hQ : Geo.SA ∅ (fun p : Fin 2 → ℝ => Q (p 1) (p 0)))
    (hne : ∀ t, ∃ r, 0 < r ∧ Q t r) (hle : ∀ t r, Q t r → r ≤ 1)
    (hdown : ∀ t r r', Q t r → 0 < r' → r' ≤ r → Q t r') :
    ∃ (M : ℕ) (c T : ℝ), 0 < c ∧ ∀ t, T ≤ t → ∃ r, 0 < r ∧ Q t r ∧ c ≤ r * t ^ M := by
  obtain ⟨P, hP, hloc⟩ := hQ.qf.off_hypersurface
  set e := (Subring.closure (∅ : Set ℝ)).subtype with he
  set φ : ℝ → ℝ := fun t => sSup {r | 0 < r ∧ Q t r} with hφ
  have hbdd : ∀ t, BddAbove {r | 0 < r ∧ Q t r} := fun t => ⟨1, fun r hr => hle t r hr.2⟩
  have hφpos : ∀ t, 0 < φ t := fun t => by
    obtain ⟨r, hr, hr'⟩ := hne t; exact hr.trans_le (le_csSup (hbdd t) ⟨hr, hr'⟩)
  have hφle : ∀ t, φ t ≤ 1 := fun t => by
    obtain ⟨r, hr⟩ := hne t; exact csSup_le ⟨r, hr⟩ fun r hr => hle t r hr.2
  have hbelow : ∀ t r, 0 < r → r < φ t → Q t r := by
    intro t r hr hr'
    obtain ⟨r', hr1, hr2⟩ := exists_lt_of_lt_csSup (hne t) hr'
    exact hdown t r' r hr1.2 hr hr2.le
  -- the algebraic equation
  have hroot : ∀ t, MvPolynomial.eval₂ e (Fin.cons (φ t) fun _ => t) P = 0 := by
    intro t
    by_contra h
    have h1 := hloc _ h
    have hc : Tendsto (fun u : ℝ => (Fin.cons u fun _ => t : Fin 2 → ℝ)) (𝓝 (φ t))
        (𝓝 (Fin.cons (φ t) fun _ => t)) :=
      (by fun_prop : Continuous fun u : ℝ => (Fin.cons u fun _ => t : Fin 2 → ℝ)).continuousAt
    have h2 := hc.eventually h1
    simp only [Fin.cons_zero, Fin.cons_one] at h2
    obtain ⟨u, hu, hu'⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (φ t)))).exists
    have hu' : φ t < u := hu'
    obtain ⟨v, ⟨hv, hv0⟩, hv'⟩ := (((h2.and (lt_mem_nhds (hφpos t))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (φ t)))).exists
    have h3 : Q t u := hu.2 (hv.1 (hbelow t v hv0 hv'))
    exact absurd (le_csSup (hbdd t) ⟨(hφpos t).trans hu', h3⟩) (not_le.2 hu')
  -- as a polynomial in `r` over `ℝ[t]`
  let ψ : MvPolynomial (Fin 1) (Subring.closure (∅ : Set ℝ)) →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp e) fun _ => Polynomial.X
  have hψ : ∀ p t, (ψ p).eval t = MvPolynomial.eval₂Hom e (fun _ => t) p := by
    intro p t
    have : (Polynomial.evalRingHom t).comp ψ = MvPolynomial.eval₂Hom e (fun _ => t) := by
      ext x <;> simp [ψ]
    exact congrArg (fun f => f p) this
  have hψi : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have : MvPolynomial.map e p = 0 := by
      refine MvPolynomial.funext fun x => ?_
      have hx : x = fun _ => x 0 := by ext i; exact congrArg x (Subsingleton.elim i 0)
      rw [MvPolynomial.eval_map, hx, map_zero]
      have := hψ p (x 0)
      rw [hp, Polynomial.eval_zero] at this
      exact this.symm
    exact (MvPolynomial.map_injective e (Subring.subtype_injective _)) (by rw [this, map_zero])
  set q := (MvPolynomial.finSuccEquiv _ 1 P).map ψ with hq
  have hq0 : q ≠ 0 := by
    rw [hq, Ne, Polynomial.map_eq_zero_iff hψi]
    exact ((MvPolynomial.finSuccEquiv _ 1).injective.ne hP).trans_eq (map_zero _)
  have hqr : ∀ t, ∑ j ∈ Finset.range (q.natDegree + 1), (q.coeff j).eval t * φ t ^ j = 0 := by
    intro t
    have h1 := Geo.SA.eval₂_finSuccEquiv (e := e) P (φ t) (fun _ => t)
    rw [hroot t] at h1
    have h2 : q.eval₂ (Polynomial.evalRingHom t) (φ t) = 0 := by
      rw [hq, Polynomial.eval₂_map, ← h1]
      congr 1
      ext x <;> simp [ψ]
    rw [Polynomial.eval₂_eq_sum_range] at h2
    exact h2
  set j₀ := q.natTrailingDegree with hj₀
  have hj0 : q.coeff j₀ ≠ 0 := by
    have := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hq0
    exact this
  obtain ⟨c, hc0, hc⟩ := (Polynomial.isBigO_atTop_of_degree_le (1 : Polynomial ℝ) (q.coeff j₀) (by
    rw [Polynomial.degree_one]; exact Polynomial.zero_le_degree_iff.2 hj0)).exists_pos
  set M := (Finset.range (q.natDegree + 1)).sup fun j => (q.coeff j).natDegree with hM
  have hup : ∀ j ∈ Finset.range (q.natDegree + 1), ∃ C, 0 ≤ C ∧ ∀ᶠ t in atTop,
      |(q.coeff j).eval t| ≤ C * t ^ M := by
    intro j hj
    obtain ⟨C, hC0, hC⟩ := (Polynomial.isBigO_atTop_of_degree_le (q.coeff j)
      (Polynomial.X ^ M : Polynomial ℝ) (by
        rw [Polynomial.degree_X_pow]
        exact Polynomial.degree_le_of_natDegree_le (Finset.le_sup
          (f := fun j => (q.coeff j).natDegree) hj))).exists_pos
    refine ⟨C, hC0.le, ?_⟩
    filter_upwards [hC.bound, eventually_ge_atTop 0] with t ht ht0
    simpa [abs_of_nonneg ht0] using ht
  choose! C hC0 hC using hup
  have hall : ∀ᶠ t in atTop, ∀ j ∈ Finset.range (q.natDegree + 1),
      |(q.coeff j).eval t| ≤ C j * t ^ M :=
    (Finset.eventually_all _).2 hC
  set K := ∑ j ∈ Finset.range (q.natDegree + 1), C j with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg hC0
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hall.and hc.bound).and (eventually_ge_atTop 1))
  refine ⟨M, 1 / (2 * c * (K + 1)), T, by positivity, fun t ht => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hT t ht
  refine ⟨φ t / 2, half_pos (hφpos t), hbelow t _ (half_pos (hφpos t)) (half_lt_self (hφpos t)), ?_⟩
  have hf0 := hφpos t
  have hf1 := hφle t
  have ht0 : (0 : ℝ) ≤ t ^ M := by positivity
  have hmem : j₀ ∈ Finset.range (q.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree q))
  have h4 : |(q.coeff j₀).eval t| * φ t ^ j₀ ≤ K * t ^ M * φ t ^ (j₀ + 1) := by
    have h5 := hqr t
    rw [← Finset.add_sum_erase _ _ hmem] at h5
    have h6 : (q.coeff j₀).eval t * φ t ^ j₀ =
        -∑ j ∈ (Finset.range (q.natDegree + 1)).erase j₀, (q.coeff j).eval t * φ t ^ j := by
      linarith
    rw [← abs_of_pos (pow_pos hf0 j₀), ← abs_mul, h6, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ (Finset.range (q.natDegree + 1)).erase j₀, C j * t ^ M * φ t ^ (j₀ + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_of_mem_erase hj
          rw [abs_mul, abs_of_pos (pow_pos hf0 j)]
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
          · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h]
            simp only [Polynomial.eval_zero, abs_zero, zero_mul]
            have := hC0 j hj'; positivity
          · have := hC0 j hj'
            exact mul_le_mul (h1 j hj') (pow_le_pow_of_le_one hf0.le hf1 h) (by positivity)
              (by positivity)
      _ ≤ ∑ j ∈ Finset.range (q.natDegree + 1), C j * t ^ M * φ t ^ (j₀ + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j hj _ => ?_
          have := hC0 j hj; positivity
      _ = _ := by rw [hK, Finset.sum_mul, Finset.sum_mul]
  have h7 : |(q.coeff j₀).eval t| ≤ K * t ^ M * φ t := by
    have h8 := pow_pos hf0 j₀
    refine le_of_mul_le_mul_right ?_ h8
    calc _ ≤ _ := h4
      _ = _ := by rw [pow_succ]; ring
  have h9 : 1 ≤ c * (K * t ^ M * φ t) := by
    have : (1 : ℝ) ≤ c * |(q.coeff j₀).eval t| := by simpa using h2
    exact this.trans (by gcongr)
  rw [div_le_iff₀ (by positivity)]
  have h10 : 0 ≤ c * (t ^ M * φ t) := by positivity
  nlinarith

/-! ## Essential boundedness -/

theorem ess_bounded {N : ℕ} {f g : (Fin N → ℝ) → ℂ} (hf : Geo.SA ∅ f) (hg : Geo.SA ∅ g)
    (hi : ∀ m : ℕ, Integrable fun x => f x ^ m * g x) :
    ∃ R : ℝ, ∀ᵐ x, g x ≠ 0 → ‖f x‖ ≤ R := by
  by_contra hcon
  push Not at hcon
  have hfm := measurable_of_sa hf
  have hgm := measurable_of_sa hg
  let Q : ℝ → ℝ → Prop := fun t r => 0 < r ∧ r ≤ 1 ∧ ∃ x : Fin N → ℝ,
    ∀ y : Fin N → ℝ, (∀ i, |y i - x i| < r) → t < ‖f y‖ ∧ r ≤ ‖g y‖
  have hQ : Geo.SA ∅ (fun p : Fin 2 → ℝ => Q (p 1) (p 0)) := by
    simp only [Q]; sadef
  have hne : ∀ t, ∃ r, 0 < r ∧ Q t r := by
    intro t
    have h1 : volume {x | t < ‖f x‖ ∧ g x ≠ 0} ≠ 0 := by
      intro h0
      refine hcon t ?_
      rw [ae_iff]
      convert h0 using 2
      ext x; simp only [mem_ofPred_eq]; push Not; tauto
    have h2 : ∃ n : ℕ, volume {x | t < ‖f x‖ ∧ 1 / ((n : ℝ) + 1) ≤ ‖g x‖} ≠ 0 := by
      by_contra h0
      push Not at h0
      refine h1 (measure_mono_null (fun x hx => ?_) (measure_iUnion_null h0))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx.2)
      exact mem_iUnion.2 ⟨n, hx.1, hn.le⟩
    obtain ⟨n, hn⟩ := h2

    have hint : (interior {x | t < ‖f x‖ ∧ 1 / ((n : ℝ) + 1) ≤ ‖g x‖}).Nonempty := by
      by_contra h4
      rw [not_nonempty_iff_eq_empty] at h4
      have h5 : Geo.SA {t} (fun x => x ∈ {x | t < ‖f x‖ ∧ 1 / ((n : ℝ) + 1) ≤ ‖g x‖}) := by
        have ht : Geo.SA {t} (fun _ : Fin N → ℝ => t) := Geo.SA.of_mem rfl
        have hf' := hf.mono (empty_subset {t})
        have hg' := hg.mono (empty_subset {t})
        have hn' : Geo.SA {t} (fun _ : Fin N → ℝ => (n : ℝ)) := Geo.SA.natCast n
        simp only [mem_ofPred_eq]
        sadef
      exact hn (h5.qf.volume_zero_of_interior_empty (Subring.subtype_injective _) h4)
    obtain ⟨x, hx⟩ := hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hb⟩ := hx
    have hn1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hn2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr : 0 < min ε (1 / ((n : ℝ) + 1)) := lt_min hε hn1
    refine ⟨_, hr, hr, (min_le_right _ _).trans hn2, x, fun y hy => ?_⟩
    have := hb (mem_ball.2 ((dist_pi_lt_iff hε).2 fun i => by
      rw [Real.dist_eq]; exact (hy i).trans_le (min_le_left _ _)))
    exact ⟨this.1, (min_le_right _ _).trans this.2⟩
  obtain ⟨M, c, T, hc, hT⟩ := sa_lower Q hQ hne (fun t r h => h.2.1) (by
    rintro t r r' ⟨h1, h2, x, hx⟩ h3 h4
    refine ⟨h3, h4.trans h2, x, fun y hy => ?_⟩
    obtain ⟨a, b⟩ := hx y fun i => (hy i).trans_le h4
    exact ⟨a, h4.trans b⟩)
  set m := M * (N + 1) + 1 with hm
  set I := ∫ x, ‖f x ^ m * g x‖ with hI
  -- lower bound for `I`
  have hlow : ∀ t, max T 1 ≤ t → c ^ (N + 1) * t ≤ I := by
    intro t ht
    obtain ⟨r, hr0, ⟨-, hr1, x, hx⟩, hrc⟩ := hT t ((le_max_left _ _).trans ht)
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 < t := by linarith
    have hvol : volume.real (ball x r) = (2 * r) ^ N := by
      rw [Measure.real, Real.volume_pi_ball _ hr0]
      simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 * r) ^ N)]
    have h1 : ∫ y in ball x r, t ^ m * r ≤ I := by
      refine le_trans (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (hi m).norm.integrableOn measurableSet_ball fun y hy => ?_)
        (setIntegral_le_integral (hi m).norm (ae_of_all _ fun _ => norm_nonneg _))
      obtain ⟨h2, h3⟩ := hx y fun i => by
        rw [← Real.dist_eq]; exact (dist_le_pi_dist y x i).trans_lt hy
      rw [norm_mul, norm_pow]
      gcongr
    rw [setIntegral_const, smul_eq_mul, hvol] at h1
    refine le_trans ?_ h1
    have h2 : c ^ (N + 1) ≤ (r * t ^ M) ^ (N + 1) := by gcongr
    have h3 : (r * t ^ M) ^ (N + 1) * t = r ^ N * (t ^ m * r) := by rw [hm]; ring
    calc c ^ (N + 1) * t ≤ (r * t ^ M) ^ (N + 1) * t := by gcongr
      _ = r ^ N * (t ^ m * r) := h3
      _ ≤ (2 * r) ^ N * (t ^ m * r) := by gcongr; linarith
  have hcp : 0 < c ^ (N + 1) := by positivity
  have h1 := hlow (max (max T 1) ((I + 1) / c ^ (N + 1))) (le_max_left _ _)
  have h2 : I + 1 ≤ c ^ (N + 1) * max (max T 1) ((I + 1) / c ^ (N + 1)) := by
    rw [← div_le_iff₀' hcp]; exact le_max_right _ _
  linarith

/-! ## Reduction to one pair -/

theorem SemialgPair.exists_nice (P : SemialgPair) :
    ∃ (M : ℕ) (f g : (Fin M → ℝ) → ℂ) (R : ℝ), Nice f g R ∧
      (∀ m, mom f g m = P.moment m) ∧
      ∀ B : Set ℂ, MeasurableSet B → ∫ x in f ⁻¹' B, g x = P.mass B := by
  classical
  have hf := fun i => semialgFun_iff.1 (P.semialg_f i)
  have hg := fun i => semialgFun_iff.1 (P.semialg_g i)
  obtain ⟨M, F, G, hF, hG, hp, -⟩ := sumFam P.N P.f P.g hf hg
  have hFm := measurable_of_sa hF
  have hGm := measurable_of_sa hG
  have hpow := fun m : ℕ => hp (fun s => s ^ m) fun i => P.integrable i m
  obtain ⟨R₀, hR₀⟩ := ess_bounded hF hG fun m => (hpow m).1
  obtain ⟨n, hn⟩ := exists_nat_ge (max R₀ 0)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let f : (Fin M → ℝ) → ℂ := fun u => if ‖F u‖ ≤ n then F u else 0
  let g : (Fin M → ℝ) → ℂ := fun u => if ‖F u‖ ≤ n then G u else 0
  have hnsa : Geo.SA ∅ (fun _ : Fin M → ℝ => (n : ℝ)) := Geo.SA.natCast n
  have hae : ∀ Φ : ℂ → ℂ, (fun u => Φ (f u) * g u) =ᵐ[volume] fun u => Φ (F u) * G u := by
    intro Φ
    filter_upwards [hR₀] with u hu
    simp only [f, g]
    split_ifs with h
    · rfl
    · have : G u = 0 := by
        by_contra h0
        exact h ((hu h0).trans ((le_max_left _ _).trans hn))
      rw [this, mul_zero, mul_zero]
  have h0 := (hpow 0).1.congr (hae fun s => s ^ 0).symm
  simp only [pow_zero, one_mul] at h0
  have hfs : Geo.SA ∅ f := by simp only [f]; sadef
  refine ⟨M, f, g, n, ⟨hfs, by simp only [g]; sadef, fun u => ?_, h0⟩, fun m => ?_, fun B hB => ?_⟩
  · simp only [f]; split_ifs with h
    · exact h
    · simp
  · rw [mom, SemialgPair.moment, ← (hpow m).2]
    exact integral_congr_ae (hae fun s => s ^ m)
  · have key : ∀ {n : ℕ} (T k : (Fin n → ℝ) → ℂ),
        (fun x => B.indicator (fun _ => (1 : ℂ)) (T x) * k x) = (T ⁻¹' B).indicator k := by
      intro n T k
      funext x
      by_cases h : T x ∈ B
      · rw [indicator_of_mem h, indicator_of_mem (show x ∈ T ⁻¹' B from h), one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ T ⁻¹' B from h), zero_mul]
    have h1 := hp (B.indicator fun _ => 1) fun i => by
      rw [key]
      have := P.integrable i 0
      simp only [pow_zero, one_mul] at this
      exact this.indicator (measurable_of_sa (hf i) hB)
    have h2 := integral_congr_ae (hae (B.indicator fun _ => 1))
    rw [h1.2] at h2
    simp only [key] at h2
    rw [integral_indicator (measurable_of_sa hfs hB)] at h2
    rw [h2, SemialgPair.mass]
    exact Finset.sum_congr rfl fun i _ => integral_indicator (measurable_of_sa (hf i) hB)

end SemialgMoments

end
