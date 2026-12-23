module

public import SemialgMoments.AlgGerm
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Theorem 1.6 and Corollary 1.7 (i): algebraic generating functions of moments
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Evaluating power series -/

/-- `φ` converges absolutely at `t`, with sum `v`. -/
def Ev (φ : PowerSeries ℂ) (t v : ℂ) : Prop :=
  (Summable fun n => ‖PowerSeries.coeff n φ * t ^ n‖) ∧
    HasSum (fun n => PowerSeries.coeff n φ * t ^ n) v

namespace Ev
variable {φ ψ : PowerSeries ℂ} {t v w : ℂ}

theorem unique (h : Ev φ t v) (h' : Ev φ t w) : v = w := h.2.unique h'.2

theorem zero : Ev 0 t 0 := by constructor <;> simp [summable_zero, hasSum_zero]

theorem add (h : Ev φ t v) (h' : Ev ψ t w) : Ev (φ + ψ) t (v + w) := by
  have e : ∀ n, PowerSeries.coeff n (φ + ψ) * t ^ n =
      PowerSeries.coeff n φ * t ^ n + PowerSeries.coeff n ψ * t ^ n := fun n => by
    rw [map_add, add_mul]
  constructor
  · simp_rw [e]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) (h.1.add h'.1)
  · simp_rw [e]; exact h.2.add h'.2

theorem mul (h : Ev φ t v) (h' : Ev ψ t w) : Ev (φ * ψ) t (v * w) := by
  have e : ∀ n, PowerSeries.coeff n (φ * ψ) * t ^ n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (PowerSeries.coeff p.1 φ * t ^ p.1) * (PowerSeries.coeff p.2 ψ * t ^ p.2) := fun n => by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]; ring
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm h.1 h'.1
  constructor
  · simp_rw [e]; exact h1
  · simp_rw [e]
    have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.1 h'.1
    rw [h.2.tsum_eq, h'.2.tsum_eq] at h2
    rw [h2]; exact h1.of_norm.hasSum

theorem one : Ev 1 t 1 := by
  have e : ∀ n, n ≠ 0 → PowerSeries.coeff n (1 : PowerSeries ℂ) * t ^ n = 0 := fun n hn => by
    rw [PowerSeries.coeff_one, ite_eq_right hn, zero_mul]
  constructor
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
      rw [e n (by simpa using hn), norm_zero]
  · have := hasSum_single (f := fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) * t ^ n) 0 e
    simpa using this

theorem pow (h : Ev φ t v) (j : ℕ) : Ev (φ ^ j) t (v ^ j) := by
  induction j with
  | zero => simpa using one
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem poly (p : Polynomial ℂ) : Ev (p : PowerSeries ℂ) t (p.eval t) := by
  have e : ∀ n ∉ Finset.range (p.natDegree + 1),
      PowerSeries.coeff n (p : PowerSeries ℂ) * t ^ n = 0 := fun n hn => by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by simpa using hn), zero_mul]
  constructor
  · exact summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun n hn => by
      rw [e n hn, norm_zero]
  · rw [Polynomial.eval_eq_sum_range]
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) e
    simpa only [Polynomial.coeff_coe] using this

theorem sum {ι : Type*} (s : Finset ι) {φ : ι → PowerSeries ℂ} {v : ι → ℂ}
    (h : ∀ i ∈ s, Ev (φ i) t (v i)) : Ev (∑ i ∈ s, φ i) t (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Ev

/-! ## Descent of a relation to `ℚ̄` -/

theorem descend {M : ℕ → ℂ} (hM : ∀ m, M m ∈ KZ.Qbar)
    (h : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk M)) :
    ∃ (n : ℕ) (q : ℕ → Polynomial ℂ), (∀ j, QPoly (q j)) ∧ (∀ j, n ≤ j → q j = 0) ∧
      (∃ j, q j ≠ 0) ∧ ∑ j ∈ Finset.range n, (q j : PowerSeries ℂ) * PowerSeries.mk M ^ j = 0 := by
  obtain ⟨P, hP, hPG⟩ := h
  obtain ⟨j₀, hj₀⟩ : ∃ j, P.coeff j ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hP (Polynomial.ext (by simpa using hcon))
  obtain ⟨k₀, hk₀⟩ : ∃ k, (P.coeff j₀).coeff k ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hj₀ (Polynomial.ext (by simpa using hcon))
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual KZ.Qbar ℂ, l ((P.coeff j₀).coeff k₀) ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hk₀ ((Module.forall_dual_apply_eq_zero_iff KZ.Qbar _).1 hcon)
  let q : ℕ → Polynomial ℂ := fun j => ∑ k ∈ Finset.range ((P.coeff j).natDegree + 1),
    Polynomial.C ((l ((P.coeff j).coeff k) : KZ.Qbar) : ℂ) * Polynomial.X ^ k
  have hq : ∀ j k, (q j).coeff k = ((l ((P.coeff j).coeff k) : KZ.Qbar) : ℂ) := by
    intro j k
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using h)]; simp
  have hG : ∀ j n, PowerSeries.coeff n (PowerSeries.mk M ^ j) ∈ KZ.Qbar := by
    intro j
    induction j with
    | zero => intro n; rw [pow_zero, PowerSeries.coeff_one]; split_ifs
              · exact one_mem _
              · exact zero_mem _
    | succ j ih =>
      intro n
      rw [pow_succ, PowerSeries.coeff_mul]
      exact sum_mem fun p _ => mul_mem (ih _) (by rw [PowerSeries.coeff_mk]; exact hM _)
  refine ⟨P.natDegree + 1, q, fun j k => by rw [hq]; exact (l _).2, fun j hj => ?_, ⟨j₀, fun h => ?_⟩, ?_⟩
  · have h0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    ext k; rw [hq, h0]; simp
  · have := hq j₀ k₀
    rw [h, Polynomial.coeff_zero] at this
    exact hl (Subtype.ext this.symm)
  · ext n
    rw [Polynomial.aeval_eq_sum_range] at hPG
    have h1 := congrArg (PowerSeries.coeff n) hPG
    simp only [map_sum, Algebra.smul_def, PowerSeries.algebraMap_apply',
      PowerSeries.coeff_mul, map_zero] at h1 ⊢
    have h2 : ∀ (j : ℕ) (p : ℕ × ℕ), PowerSeries.coeff p.1 (q j : PowerSeries ℂ) *
        PowerSeries.coeff p.2 (PowerSeries.mk M ^ j) =
        ((l ((P.coeff j).coeff p.1 * PowerSeries.coeff p.2 (PowerSeries.mk M ^ j)) : KZ.Qbar) : ℂ) := by
      intro j p
      have h3 := l.map_smul (⟨_, hG j p.2⟩ : KZ.Qbar) ((P.coeff j).coeff p.1)
      rw [Algebra.smul_def] at h3
      have h4 : algebraMap KZ.Qbar ℂ ⟨_, hG j p.2⟩ * (P.coeff j).coeff p.1 =
        (P.coeff j).coeff p.1 * PowerSeries.coeff p.2 (PowerSeries.mk M ^ j) := mul_comm _ _
      rw [h4] at h3
      rw [h3, Polynomial.coeff_coe, hq, smul_eq_mul, mul_comm]; rfl
    simp_rw [h2]
    have h5 := congrArg (fun z => ((l z : KZ.Qbar) : ℂ)) h1
    simp only [map_sum, map_zero] at h5
    simpa using h5

/-! ## Principal parts with algebraic coefficients -/

theorem taylor_qbar (p q₁ : Polynomial KZ.Qbar) (a : KZ.Qbar) (h : q₁.eval a ≠ 0) (n : ℕ) :
    ∃ (t : ℕ → KZ.Qbar) (p' : Polynomial KZ.Qbar),
      p = q₁ * (∑ i ∈ Finset.range n, Polynomial.C (t i) * (Polynomial.X - Polynomial.C a) ^ i) +
        (Polynomial.X - Polynomial.C a) ^ n * p' := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0, p, by simp⟩
  | succ n ih =>
    obtain ⟨t, p', hp⟩ := ih
    have h1 : (p' - Polynomial.C (p'.eval a / q₁.eval a) * q₁).IsRoot a := by
      simp [Polynomial.IsRoot, div_mul_cancel₀ _ h]
    obtain ⟨p'', hp''⟩ := Polynomial.dvd_iff_isRoot.2 h1
    refine ⟨fun i => if i = n then p'.eval a / q₁.eval a else t i, p'', ?_⟩
    rw [Finset.sum_range_succ]
    have h2 : ∑ i ∈ Finset.range n, Polynomial.C (if i = n then p'.eval a / q₁.eval a else t i) *
        (Polynomial.X - Polynomial.C a) ^ i =
        ∑ i ∈ Finset.range n, Polynomial.C (t i) * (Polynomial.X - Polynomial.C a) ^ i :=
      Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_range.1 hi).ne]
    simp only [h2, ite_true]
    rw [pow_succ, mul_assoc _ (Polynomial.X - Polynomial.C a), ← hp'']
    conv_lhs => rw [hp]
    ring

theorem principal_part_qbar {p q : Polynomial ℂ} (hp : QPoly p) (hq : QPoly q) (hq0 : q ≠ 0) {a : ℂ}
    (ha : a ∈ KZ.Qbar) : ∃ (n : ℕ) (c : ℕ → ℂ) (h : ℂ → ℂ), (∀ k, c k ∈ KZ.Qbar) ∧
      (∀ k, n ≤ k → c k = 0) ∧ AnalyticAt ℂ h a ∧ ∀ᶠ s in 𝓝[≠] a,
        p.eval s / q.eval s = (∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ (k + 1)) + h s := by
  classical
  obtain ⟨p₀, rfl⟩ := hp.mem_range
  obtain ⟨q₀, rfl⟩ := hq.mem_range
  have hq₀ : q₀ ≠ 0 := by rintro rfl; simp at hq0
  set b : KZ.Qbar := ⟨a, ha⟩ with hb
  set n := q₀.rootMultiplicity b
  obtain ⟨q₁, hq₁, hq₁'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q₀ hq₀ b
  have hq1b : q₁.eval b ≠ 0 := fun h => hq₁' (Polynomial.dvd_iff_isRoot.2 h)
  obtain ⟨t, p', hp'⟩ := taylor_qbar p₀ q₁ b hq1b n
  let ι := algebraMap KZ.Qbar ℂ
  have hιb : ι b = a := rfl
  have hq1a : (q₁.map ι).eval a ≠ 0 := by
    rw [← hιb, Polynomial.eval_map, Polynomial.eval₂_hom]
    exact (map_ne_zero ι).2 hq1b
  refine ⟨n, fun k => if k < n then ι (t (n - 1 - k)) else 0,
    fun s => (p'.map ι).eval s / (q₁.map ι).eval s, fun k => ?_, fun k hk => ite_eq_right (by omega),
    ((p'.map ι).differentiable.analyticAt a).div ((q₁.map ι).differentiable.analyticAt a) hq1a, ?_⟩
  · beta_reduce
    split_ifs
    · exact (t _).2
    · exact zero_mem _
  · have h1 : ∀ᶠ s in 𝓝[≠] a, (q₁.map ι).eval s ≠ 0 :=
      ((q₁.map ι).continuous.continuousAt.eventually_ne hq1a).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1] with s hsa hs
    have h0 : s - a ≠ 0 := sub_ne_zero.2 hsa
    have h2 : (q₀.map ι).eval s = (s - a) ^ n * (q₁.map ι).eval s := by
      conv_lhs => rw [hq₁]
      simp [Polynomial.map_mul, Polynomial.map_pow, hιb, n]
    have h3 : (p₀.map ι).eval s = (q₁.map ι).eval s *
        (∑ i ∈ Finset.range n, ι (t i) * (s - a) ^ i) + (s - a) ^ n * (p'.map ι).eval s := by
      conv_lhs => rw [hp']
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sum,
        Polynomial.eval_finsetSum, hιb]
    rw [h2, h3, ← Finset.sum_range_reflect]
    have h4 : ∑ k ∈ Finset.range n, (if k < n then ι (t (n - 1 - k)) else 0) * (s - a)⁻¹ ^ (k + 1) =
        (∑ k ∈ Finset.range n, ι (t (n - 1 - k)) * (s - a) ^ (n - 1 - k)) / (s - a) ^ n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      rw [ite_eq_left hk]
      have : (s - a) ^ n = (s - a) ^ (n - 1 - k) * (s - a) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [this, inv_pow]; field_simp
    rw [h4]; field_simp

/-! ## Theorem 1.6 -/

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

theorem nice_point {a c : ℂ} (ha : a ∈ KZ.Qbar) (hc : c ∈ KZ.Qbar) :
    Nice (N := 0) (fun _ => a) (fun _ => c) ‖a‖ where
  sa_f := sa_qbar ha
  sa_g := sa_qbar hc
  bd := fun _ => le_rfl
  int_g := by
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
      rw [volume_pi, Measure.pi_of_empty]; infer_instance
    exact integrable_const c

theorem integral_fin_zero (F : (Fin 0 → ℝ) → ℂ) : ∫ x, F x = F 0 := by
  rw [volume_pi, Measure.pi_of_empty, integral_dirac]
  congr 1; exact Subsingleton.elim _ _

theorem alg_nice (hn : Nice f g R) (hm : ∀ m, mom f g m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk (mom f g))) :
    ∃ (S : Finset ℂ) (c : ℂ → ℂ), (∀ a ∈ S, a ∈ KZ.Qbar ∧ c a ∈ KZ.Qbar ∧
        piP (c a - ∫ x in f ⁻¹' {a}, g x)) ∧
      (∃ T : ℝ, ∀ s, T < ‖s‖ → Phi volume f g s = ∑ a ∈ S, c a / (s - a)) ∧
      ∀ m, mom f g m = ∑ a ∈ S, c a * a ^ m := by
  classical
  obtain ⟨n, q, hqQ, hqn, ⟨j₀, hj₀⟩, hrel⟩ := descend hm halg
  -- the relation as an identity of functions
  have hR0 := hn.nonneg
  have hEv : ∀ s : ℂ, R < ‖s‖ → Ev (PowerSeries.mk (mom f g)) s⁻¹ (s * Phi volume f g s) := by
    intro s hs
    have hs0 : s ≠ 0 := norm_pos_iff.1 (hR0.trans_lt hs)
    have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
    constructor
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        ((summable_geometric_of_lt_one (r := R * ‖s‖⁻¹) (by positivity) (by
          rw [← div_eq_mul_inv, div_lt_one hsn]; exact hs)).mul_left (∫ x, ‖g x‖))
      rw [PowerSeries.coeff_mk, norm_mul, norm_pow, norm_inv, mul_pow]
      calc _ ≤ (R ^ m * ∫ x, ‖g x‖) * ‖s‖⁻¹ ^ m := by
            gcongr; exact norm_moment_le hn.meas_f hn.bd hn.int_g m
        _ = _ := by ring
    · have h1 := (hasSum_Phi hn.meas_f hn.bd hn.int_g hs).mul_left s
      refine h1.congr_fun fun m => ?_
      rw [PowerSeries.coeff_mk, pow_succ, mom]; field_simp
  have hfun : ∀ s : ℂ, R < ‖s‖ →
      ∑ j ∈ Finset.range n, (q j).eval s⁻¹ * (s * Phi volume f g s) ^ j = 0 := by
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
  have hrelJ : ∀ s : ℂ, R < ‖s‖ → ∑ j ∈ Finset.range J, (Q j).eval s * Phi volume f g s ^ j = 0 := by
    intro s hs
    have hs0 : s ≠ 0 := norm_pos_iff.1 (hR0.trans_lt hs)
    have h1 := hfun s hs
    have h2 : ∑ j ∈ Finset.range n, (q j).eval s⁻¹ * (s * Phi volume f g s) ^ j =
        ∑ j ∈ Finset.range J, (q j).eval s⁻¹ * (s * Phi volume f g s) ^ j := by
      refine (Finset.sum_subset (Finset.range_mono hJn) fun j _ hj => ?_).symm
      rw [hJ1 j (not_lt.1 fun h => hj (Finset.mem_range.2 h))]; simp
    rw [h2] at h1
    calc _ = s ^ D * ∑ j ∈ Finset.range J, (q j).eval s⁻¹ * (s * Phi volume f g s) ^ j := by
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
  obtain ⟨p, q', hp, hq', hq'0, T, hT⟩ := rational_of_algebraic hn hm (d := d) hQQ
    (by have := hQ0 _ hJ2; rwa [hd] at this) (T₀ := R) (fun s hs => by rw [← hd]; exact hrelJ s hs)
  -- principal parts
  have hpp := fun a (ha : a ∈ KZ.Qbar) => principal_part_qbar hp hq' hq'0 ha
  choose! nn cc hh hc1 hc2 hc3 hc4 using hpp
  have hZ : {s | q'.eval s = 0}.Finite := by simpa using Polynomial.finite_setOfPred_isRoot hq'0
  have hSQ : ∀ a ∈ hZ.toFinset, a ∈ KZ.Qbar := fun a ha => root_mem_qbar hq' hq'0 (by simpa using ha)
  have hprin : ∀ a ∈ KZ.Qbar, piP (cc a 0 - ∫ x in f ⁻¹' {a}, g x) ∧ ∀ k, 1 ≤ k → cc a k = 0 := by
    intro a ha
    obtain ⟨h1, h2⟩ := principal_parts_at hn hZ (r := fun s => p.eval s / q'.eval s) (fun s hs =>
      (p.differentiable s).div (q'.differentiable s) hs) (fun s hs => (hT s hs).2) ha
      (hc3 a ha).continuousAt (hc4 a ha) (hc2 a ha)
    exact ⟨h1, fun k hk => eq_zero_of_piP (hc1 a ha k) (h2 k hk)⟩
  have hc5 : ∀ a ∈ KZ.Qbar, ∀ᶠ s in 𝓝[≠] a,
      p.eval s / q'.eval s = cc a 0 / (s - a) + hh a s := by
    intro a ha
    filter_upwards [hc4 a ha] with s hs
    rw [hs]
    congr 1
    rcases Nat.eq_zero_or_pos (nn a) with h | h
    · rw [h, hc2 a ha 0 (by omega)]; simp
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 h) fun k _ hk => by
        rw [(hprin a ha).2 k (by omega), zero_mul]]
      simp [div_eq_mul_inv]
  set S := hZ.toFinset with hS
  let W : ℂ → ℂ := fun s => if s ∈ S then hh s s - ∑ b ∈ S.erase s, cc b 0 / (s - b)
    else p.eval s / q'.eval s - ∑ b ∈ S, cc b 0 / (s - b)
  have hWd : Differentiable ℂ W := by
    intro a
    by_cases ha : a ∈ S
    · have haQ := hSQ a ha
      have h1 : W =ᶠ[𝓝 a] fun s => hh a s - ∑ b ∈ S.erase a, cc b 0 / (s - b) := by
        have h2 : ∀ᶠ s in 𝓝[≠] a, W s = hh a s - ∑ b ∈ S.erase a, cc b 0 / (s - b) := by
          have h3 : ∀ᶠ s in 𝓝[≠] a, s ∉ S := by
            have h4 : ∀ᶠ s in 𝓝 a, s ∉ (S : Set ℂ) \ {a} :=
              (S.finite_toSet.sdiff (t := {a})).isClosed.isOpen_compl.mem_nhds (by simp)
            filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h5 h6 h7
            exact h5 ⟨h7, h6⟩
          filter_upwards [hc5 a haQ, h3] with s h5 h6
          simp only [W]
          rw [ite_eq_right h6, h5, ← Finset.add_sum_erase _ _ ha]; ring
        rw [eventually_nhdsWithin_iff] at h2
        filter_upwards [h2] with s hs
        by_cases hsa : s = a
        · subst hsa; simp only [W]; rw [ite_eq_left ha]
        · exact hs hsa
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
      refine (hc3 a haQ).differentiableAt.sub (DifferentiableAt.fun_sum fun b hb => ?_)
      exact (differentiableAt_const _).div (by fun_prop)
        (sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm)
    · have hq'a : q'.eval a ≠ 0 := fun h => ha (by simpa [S] using h)
      have h1 : W =ᶠ[𝓝 a] fun s => p.eval s / q'.eval s - ∑ b ∈ S, cc b 0 / (s - b) := by
        filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds ha] with s hs
        have hs : s ∉ S := hs
        simp only [W]; rw [ite_eq_right hs]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
      refine ((p.differentiable a).div (q'.differentiable a) hq'a).sub
        (DifferentiableAt.fun_sum fun b hb => ?_)
      exact (differentiableAt_const _).div (by fun_prop)
        (sub_ne_zero.2 fun h => ha (h ▸ hb))
  have hfarS : ∀ s, T < ‖s‖ → s ∉ S := fun s hs h => (hT s hs).1 (by simpa [S] using h)
  have hWt : Tendsto W (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    obtain ⟨p1, -, hp1⟩ := exists_polynomial_part hn (q := 1) (fun i => by
      rw [Polynomial.coeff_one]; split_ifs
      · exact one_mem _
      · exact zero_mem _) hm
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
    have t2 : Tendsto (fun s : ℂ => ∑ b ∈ S, cc b 0 / (s - b)) (cobounded ℂ) (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := S) (M := ℂ)]
      refine tendsto_finsetSum _ fun b _ => ?_
      have : Tendsto (fun s : ℂ => s - b) (cobounded ℂ) (cobounded ℂ) := by
        simpa [sub_eq_add_neg] using tendsto_add_const_cobounded (-b)
      have h5 := ((tendsto_inv₀_cobounded (α := ℂ)).comp this).const_mul (cc b 0)
      rw [mul_zero] at h5
      exact h5
    have t3 := t1.sub t2
    rw [sub_zero] at t3
    refine t3.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop T] with s hs
    simp only [W]; rw [ite_eq_right (hfarS s hs), (hT s hs).2]
  have hPhi : ∀ s, T < ‖s‖ → Phi volume f g s = ∑ a ∈ S, cc a 0 / (s - a) := by
    intro s hs
    have h1 := hWd.apply_eq_of_tendsto_cocompact s hWt
    simp only [W] at h1
    rw [ite_eq_right (hfarS s hs), ← (hT s hs).2] at h1
    exact sub_eq_zero.1 h1
  refine ⟨S, fun a => cc a 0, fun a ha => ⟨hSQ a ha, hc1 a (hSQ a ha) 0, (hprin a (hSQ a ha)).1⟩,
    ⟨T, hPhi⟩, fun m => ?_⟩
  -- moments from circle integrals
  obtain ⟨C, hC⟩ := S.finite_toSet.isBounded.exists_norm_le
  set r := max (max R T) (max C 0) + 1 with hr
  have hr1 : R < r := by have := (le_max_left R T).trans (le_max_left _ (max C 0)); linarith
  have hr2 : T < r := by have := (le_max_right R T).trans (le_max_left _ (max C 0)); linarith
  have hr3 : C < r := by have := (le_max_left C 0).trans (le_max_right (max R T) _); linarith
  have hr4 : 0 < r := by have := (le_max_right C 0).trans (le_max_right (max R T) _); linarith
  have h1 := circle_Phi hn hr1 m
  have h2 : ∀ a ∈ S, (∮ s in C(0, r), s ^ m * (cc a 0 / (s - a))) =
      2 * Real.pi * Complex.I * (cc a 0 * a ^ m) := by
    intro a ha
    have h3 := circle_Phi (nice_point (hSQ a ha) (hc1 a (hSQ a ha) 0))
      (lt_of_le_of_lt (hC a ha) hr3) m
    simp only [Phi, mom, integral_fin_zero] at h3
    rw [mul_comm (cc a 0), ← h3]
    congr 1; ext s; rw [div_eq_mul_inv, mul_comm (cc a 0)]
  have h4 : (∮ s in C(0, r), s ^ m * Phi volume f g s) =
      ∮ s in C(0, r), ∑ a ∈ S, s ^ m * (cc a 0 / (s - a)) := by
    refine circleIntegral.integral_congr hr4.le fun s hs => ?_
    have : ‖s‖ = r := by simpa using hs
    beta_reduce
    rw [hPhi s (by rw [this]; exact hr2), Finset.mul_sum]
  have h5 : ∀ a ∈ S, CircleIntegrable (fun s => s ^ m * (cc a 0 / (s - a))) 0 r := by
    intro a ha
    refine ContinuousOn.circleIntegrable hr4.le ((continuous_pow m).continuousOn.mul
      (continuousOn_const.div (by fun_prop) fun s hs h0 => ?_))
    have h6 : ‖s‖ = r := by simpa using hs
    rw [sub_eq_zero.1 h0] at h6
    exact absurd (hC a ha) (not_le.2 (h6 ▸ hr3))
  rw [h4, circleIntegral.integral_fun_sum h5, Finset.sum_congr rfl h2, ← Finset.mul_sum] at h1
  exact (mul_left_cancel₀ Complex.two_pi_I_ne_zero h1).symm

/-- **Theorem 1.6.** If all moments of a semialgebraic pair are algebraic, and the generating
function `Σ M_m t^m` is algebraic over `ℂ(t)`, then `Σ_m M_m s^{-m-1} = Σ_a c_a/(s-a)`, a finite
sum with `a, c_a ∈ ℚ̄` and `c_a - μ(f = a) ∈ π𝒫`. -/
theorem theorem_alg_i (P : SemialgPair) (hm : ∀ m, P.moment m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)) :
    ∃ (S : Finset ℂ) (c : ℂ → ℂ),
      (∀ a ∈ S, a ∈ KZ.Qbar ∧ c a ∈ KZ.Qbar ∧ piP (c a - P.mass {a})) ∧
      (∃ T : ℝ, ∀ s, T < ‖s‖ →
        HasSum (fun m => P.moment m * s⁻¹ ^ (m + 1)) (∑ a ∈ S, c a / (s - a))) ∧
      ∀ m, P.moment m = ∑ a ∈ S, c a * a ^ m := by
  obtain ⟨M, f, g, R, hn, hmm, hB⟩ := P.exists_nice
  have e : mom f g = P.moment := funext hmm
  obtain ⟨S, c, h1, ⟨T, hT⟩, h3⟩ := alg_nice hn (fun m => by rw [hmm]; exact hm m) (by rwa [e])
  refine ⟨S, c, fun a ha => ?_, ⟨max R T, fun s hs => ?_⟩, fun m => by rw [← hmm, h3]⟩
  · obtain ⟨h4, h5, h6⟩ := h1 a ha
    exact ⟨h4, h5, by rwa [← hB _ (measurableSet_singleton a)]⟩
  · rw [← hT s ((le_max_right _ _).trans_lt hs), ← e]
    exact hasSum_Phi hn.meas_f hn.bd hn.int_g ((le_max_left _ _).trans_lt hs)

/-- **Corollary 1.7 (i).** Moments of a semialgebraic pair that are algebraic numbers with algebraic
generating function are finite sums `Σ c_α α^m`, with `α, c_α ∈ ℚ̄`. -/
theorem corollary_catalan {a : ℕ → ℂ} (ha : ∀ m, a m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk a)) (P : SemialgPair)
    (hP : ∀ m, P.moment m = a m) :
    ∃ (S : Finset ℂ) (c : ℂ → ℂ), (∀ α ∈ S, α ∈ KZ.Qbar ∧ c α ∈ KZ.Qbar) ∧
      ∀ m, a m = ∑ α ∈ S, c α * α ^ m := by
  obtain rfl : P.moment = a := funext hP
  obtain ⟨S, c, h1, -, h3⟩ := theorem_alg_i P ha halg
  exact ⟨S, c, fun α hα => ⟨(h1 α hα).1, (h1 α hα).2.1⟩, h3⟩

end SemialgMoments

end
