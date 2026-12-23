module

public import SemialgMoments.PairThms
public import SemialgMoments.K.Base
public import SemialgMoments.K.Rational
public import SemialgMoments.K.Growth

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`SemialgMoments.PairThms`. -/

open MeasureTheory Metric Set Filter Topology
open_orig Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

namespace SemialgMoments.K

/-! ## `1/π` and `k(i) ∩ π𝒫_k` -/

/-- If `1/π ∉ 𝒫_k` then `k(i) ∩ π𝒫_k = 0`. -/
theorem eq_zero_of_piP (hpi : (Real.pi : ℂ)⁻¹ ∉ periodRing KR) {a : ℂ} (ha : a ∈ Qb) (h : piP KR a) : a = 0 := by
  by_contra h0
  obtain ⟨p, hp, hap⟩ := h
  apply hpi
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp0 : p ≠ 0 := by rintro rfl; exact h0 (by rw [hap, mul_zero])
  have : (Real.pi : ℂ)⁻¹ = a⁻¹ * p := by rw [hap]; field_simp
  rw [this]; exact mul_mem (qbar_mem_periodRing (inv_mem ha)) hp

/-! ## Theorem 1.2 -/

/-- **Theorem 1.2.** If the moments vanish for large `m`, then `μ(f ≠ 0)`, `μ(f = a)` for `a ≠ 0`,
and all moments `M_j`, `j ≥ 1`, lie in `π𝒫`. -/
theorem theorem_mass (P : SemialgPair KR) (h : ∃ m₀, ∀ m ≥ m₀, P.moment m = 0) :
    piP KR (P.mass {0}ᶜ) ∧ (∀ a ≠ 0, piP KR (P.mass {a})) ∧ ∀ j ≥ 1, piP KR (P.moment j) := by
  obtain ⟨M, f, g, R, hn, hm, hB⟩ := P.exists_nice
  obtain ⟨m₀, h⟩ := h
  obtain ⟨h1, h2, h3⟩ := mass_nice hn (m₀ := m₀) fun m hm' => by rw [hm]; exact h m hm'
  rw [hB _ (measurableSet_singleton _).compl] at h1
  exact ⟨h1, fun a ha => hB _ (measurableSet_singleton a) ▸ h2 a ha, fun j hj => hm j ▸ h3 j hj⟩

/-! ## Corollary 1.3 -/

/-- **Corollary 1.3**, first part. -/
theorem corollary_alg (hpi : (Real.pi : ℂ)⁻¹ ∉ periodRing KR) (P : SemialgPair KR) (h0 : P.mass {0}ᶜ ≠ 0) (halg : P.mass {0}ᶜ ∈ Qb) :
    ∀ m₀, ∃ m ≥ m₀, P.moment m ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact h0 (eq_zero_of_piP hpi halg (theorem_mass P hcon).1)

/-- **Corollary 1.3**, second part: a bounded semialgebraic function, non-zero almost everywhere, on
a semialgebraic set of non-zero algebraic volume has infinitely many non-zero moments. -/
theorem corollary_alg_set (hpi : (Real.pi : ℂ)⁻¹ ∉ periodRing KR) {n : ℕ} {A : Set (Fin n → ℝ)} (hA : SemialgSet KR A)
    (hvol : (volume A).toReal ≠ 0) (hvalg : (volume A).toReal ∈ KR)
    {f : (Fin n → ℝ) → ℂ} (hf : SemialgFun KR f) {R : ℝ} (hb : ∀ x ∈ A, ‖f x‖ ≤ R)
    (hne : ∀ᵐ x, x ∈ A → f x ≠ 0) :
    ∀ m₀, ∃ m ≥ m₀, ∫ x in A, f x ^ m ≠ 0 := by
  classical
  have hfs := semialgFun_iff.1 hf
  have hAs := semialgSet_iff.1 hA
  have hAm : MeasurableSet A := hAs.qf.measurableSet
  have hfm := measurable_of_sa hfs
  have hA' : volume A ≠ ⊤ := fun h => hvol (by rw [h]; rfl)
  let g : (Fin n → ℝ) → ℂ := A.indicator fun _ => 1
  have hgs : Geo.SA kk g := by
    have : g = fun x => if x ∈ A then 1 else 0 := by ext x; simp [g, indicator]
    rw [this]; sadef
  have hi : ∀ m : ℕ, (fun x => f x ^ m * g x) = A.indicator fun x => f x ^ m := fun m => by
    ext x; by_cases h : x ∈ A <;> simp [g, h]
  let P : SemialgPair KR :=
    { r := 1
      N := fun _ => n
      f := fun _ => f
      g := fun _ => g
      semialg_f := fun _ => hf
      semialg_g := fun _ => semialgFun_iff.2 hgs
      integrable := fun _ m => by
        rw [hi, integrable_indicator_iff hAm]
        refine Integrable.mono' (integrableOn_const (C := R ^ m) hA')
          (hfm.pow_const m).aestronglyMeasurable ((ae_restrict_iff' hAm).2 (ae_of_all _ fun x hx => ?_))
        rw [norm_pow]; gcongr; exact hb x hx }
  have hmom : ∀ m, P.moment m = ∫ x in A, f x ^ m := fun m => by
    simp only [SemialgPair.moment, P, Finset.univ_unique, Finset.sum_singleton, hi]
    exact integral_indicator hAm
  have hmass : P.mass {0}ᶜ = ((volume A).toReal : ℂ) := by
    simp only [SemialgPair.mass, P, Finset.univ_unique, Finset.sum_singleton]
    rw [← integral_indicator (hfm (measurableSet_singleton 0).compl)]
    have : (f ⁻¹' {0}ᶜ).indicator g =ᵐ[volume] g := by
      filter_upwards [hne] with x hx
      by_cases h : x ∈ A
      · rw [indicator_of_mem (show x ∈ f ⁻¹' {0}ᶜ from hx h)]
      · by_cases h' : x ∈ f ⁻¹' {0}ᶜ
        · rw [indicator_of_mem h']
        · rw [indicator_of_notMem h']; simp [g, h]
    rw [integral_congr_ae this, integral_indicator hAm]
    simp [Measure.real]
  intro m₀
  obtain ⟨m, hm, hm'⟩ := corollary_alg hpi P (by rw [hmass]; exact_mod_cast hvol) (by
    rw [hmass]; exact ofReal_mem.2 hvalg) m₀
  exact ⟨m, hm, hmom m ▸ hm'⟩

/-! ## Theorem 1.4 -/

/-- **Theorem 1.4.** If the germ is rational, its poles are algebraic, and at each point `a` the
coefficients `c_{a,1} - μ(f = a)` and `c_{a,k}`, `k ≥ 2`, of the principal part are in `π𝒫`.
(`c k` is the coefficient of `(s-a)^{-k-1}`. By `exists_isPrincipalPart` a principal part exists at
every point.) -/
theorem theorem_rational (P : SemialgPair KR) (r : RatFunc ℂ) (h : P.GermIs r) :
    (∀ a, r.denom.eval a = 0 → a ∈ Qb) ∧
    ∀ a c, IsPrincipalPart (fun s => r.eval (RingHom.id ℂ) s) a c →
      piP KR (c 0 - P.mass {a}) ∧ ∀ k ≥ 1, piP KR (c k) := by
  obtain ⟨M, f, g, R, hn, hm, hB⟩ := P.exists_nice
  obtain ⟨ρ, h⟩ := h
  have hfar : ∀ s, max R ρ < ‖s‖ → Phi volume f g s = r.eval (RingHom.id ℂ) s := by
    intro s hs
    have h1 := hasSum_Phi hn.meas_f hn.bd hn.int_g ((le_max_left _ _).trans_lt hs)
    have h2 := h s ((le_max_right _ _).trans_lt hs)
    simp_rw [← hm] at h2
    exact h1.unique h2
  obtain ⟨h1, h2⟩ := rational_nice hn hfar
  refine ⟨h1, fun a c hc => ?_⟩
  rw [← hB _ (measurableSet_singleton a)]
  exact h2 a c hc

/-! ## Proposition 1.5 -/

section Sharp
open OAI.NumberTheory.Transcendence.KZ

/-- **Proposition 1.5**, first part: every element of `π𝒫` is the total mass of a semialgebraic
pair with `M_m = 0` for `m ≥ 1` and `μ(f = 0) = 0`. -/
theorem proposition_sharp {c : ℂ} (hc : piP KR c) :
    ∃ P : SemialgPair KR, (∀ m ≥ 1, P.moment m = 0) ∧ P.mass {0} = 0 ∧ P.moment 0 = c := by
  classical
  obtain ⟨p, hp, rfl⟩ := hc
  obtain ⟨n, φ, hφ, hφi⟩ := K.exists_integrates hp
  let e := Complex.measurableEquivPi
  have he : MeasurePreserving e := Complex.volume_preserving_equiv_pi
  let z : (Fin 2 → ℝ) → ℂ := fun y => ⟨y 0, y 1⟩
  have hze : ∀ w, z (e w) = w := fun w => by
    apply Complex.ext <;> simp [z, e, Complex.measurableEquivPi_apply]
  have hzs : Geo.SA kk z := by simp only [z]; sadef
  let D : (Fin 2 → ℝ) → ℂ := fun y => if ‖z y‖ < 1 then 1 else 0
  have hD : ∀ w, D (e w) = disc w := fun w => by
    simp only [D, hze, disc, indicator, mem_ball_zero_iff]
  have hDs : Geo.SA kk D := by simp only [D]; sadef
  let f : (Fin (n + 2) → ℝ) → ℂ := fun x => z fun j => x (Fin.natAdd n j)
  let g : (Fin (n + 2) → ℝ) → ℂ := tensorF φ D
  have hfs : Geo.SA kk f :=
    hzs.comp (f := fun x : Fin (n + 2) → ℝ => fun j => x (Fin.natAdd n j))
      (Geo.SA.pi fun i => Geo.SA.self.app _)
  have hgs : Geo.SA kk g := by simp only [g, tensorF]; sadef
  -- the master computation
  have key : ∀ Φ : ℂ → ℂ, Integrable (fun w => Φ w * disc w) →
      Integrates (fun x => Φ (f x) * g x) (p * ∫ w, Φ w * disc w) := by
    intro Φ hΦ
    have h1 : Integrates (fun y => Φ (z y) * D y) (∫ w, Φ w * disc w) := by
      constructor
      · rw [← he.integrable_comp_emb e.measurableEmbedding]
        simpa only [Function.comp_def, hze, hD] using hΦ
      · rw [← he.integral_comp e.measurableEmbedding]
        simp only [hze, hD]
    have h2 := hφi.tensor h1
    convert h2 using 1
    ext x; simp only [f, g, tensorF]; ring
  have hpi : ∀ m : ℕ, Integrable (fun w : ℂ => w ^ m * disc w) := by
    intro m
    have : (fun w : ℂ => w ^ m * disc w) = (ball (0 : ℂ) 1).indicator fun w => w ^ m := by
      ext w; by_cases h : w ∈ ball (0 : ℂ) 1 <;> simp [disc, h]
    rw [this, integrable_indicator_iff measurableSet_ball]
    exact ((continuous_pow m).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  let P : SemialgPair KR :=
    { r := 1
      N := fun _ => n + 2
      f := fun _ => f
      g := fun _ => g
      semialg_f := fun _ => semialgFun_iff.2 hfs
      semialg_g := fun _ => semialgFun_iff.2 hgs
      integrable := fun _ m => (key (fun w => w ^ m) (hpi m)).1 }
  have hmom : ∀ m, P.moment m = p * ∫ w : ℂ, w ^ m * disc w := fun m => by
    simp only [SemialgPair.moment, P, Finset.univ_unique, Finset.sum_singleton]
    exact (key (fun w => w ^ m) (hpi m)).2
  refine ⟨P, fun m hm => by rw [hmom, integral_disc_pow hm, mul_zero], ?_, ?_⟩
  · simp only [SemialgPair.mass, P, Finset.univ_unique, Finset.sum_singleton]
    have h0 : (fun w : ℂ => ({0} : Set ℂ).indicator (fun _ => (1 : ℂ)) w * disc w) =ᵐ[volume] 0 := by
      have : ∀ᵐ w : ℂ, w ≠ 0 := by simp [ae_iff]
      filter_upwards [this] with w hw
      simp [hw]
    have h1 := (key (({0} : Set ℂ).indicator fun _ => 1) ((integrable_zero _ _ _).congr h0.symm)).2
    rw [integral_congr_ae h0] at h1
    simp only [Pi.zero_apply, integral_zero, mul_zero] at h1
    rw [← integral_indicator (measurable_of_sa hfs (measurableSet_singleton 0))]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h1
    change (f ⁻¹' {0}).indicator g x = ({0} : Set ℂ).indicator (fun _ => (1 : ℂ)) (f x) * g x
    by_cases h : f x = 0
    · rw [indicator_of_mem (show x ∈ f ⁻¹' {0} from h), h]; simp
    · rw [indicator_of_notMem (show x ∉ f ⁻¹' {0} from h)]; simp [h]
  · rw [hmom]
    have : ∫ w : ℂ, w ^ 0 * disc w = Real.pi := by
      simp only [pow_zero, one_mul, disc]
      rw [integral_indicator measurableSet_ball]
      simp [Measure.real, Complex.volume_ball]
    rw [this]; ring

theorem moment_zero_eq (P : SemialgPair KR) : P.moment 0 = P.mass {0} + P.mass {0}ᶜ := by
  simp only [SemialgPair.moment, SemialgPair.mass, ← Finset.sum_add_distrib, pow_zero, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := P.integrable i 0
  simp only [pow_zero, one_mul] at hi
  rw [preimage_compl]
  exact (integral_add_compl (measurable_of_sa (semialgFun_iff.1 (P.semialg_f i))
    (measurableSet_singleton 0)) hi).symm

/-- **Proposition 1.5**, second part: the equivalence with `1/π ∈ 𝒫` (no use of `1/π ∉ 𝒫`). -/
theorem proposition_sharp_iff : (Real.pi : ℂ)⁻¹ ∈ (periodRing KR) ↔
    ∃ P : SemialgPair KR, (∀ m ≥ 1, P.moment m = 0) ∧ P.mass {0}ᶜ = 1 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · intro h
    obtain ⟨P, h1, h2, h3⟩ := proposition_sharp (c := 1) ⟨_, h, (mul_inv_cancel₀ hπ).symm⟩
    refine ⟨P, h1, ?_⟩
    rw [moment_zero_eq, h2, zero_add] at h3; exact h3
  · rintro ⟨P, h1, h2⟩
    obtain ⟨p, hp, hp'⟩ := (theorem_mass P ⟨1, h1⟩).1
    rw [h2] at hp'
    rw [inv_eq_of_mul_eq_one_right hp'.symm]; exact hp

end Sharp

/-! ## Theorem 1.8 over `k` -/

/-- The moments of a semialgebraic pair grow at most exponentially. -/
theorem SemialgPair.moment_bound (P : SemialgPair KR) :
    ∃ C R : ℝ, 0 ≤ R ∧ ∀ m, ‖P.moment m‖ ≤ C * R ^ m := by
  obtain ⟨M, f, g, R, hn, hm, -⟩ := P.exists_nice
  refine ⟨∫ x, ‖g x‖, R, hn.nonneg, fun m => ?_⟩
  rw [← hm m, mul_comm]
  exact norm_moment_le hn.meas_f hn.bd hn.int_g m

/-- **Theorem 1.8** for functions semialgebraic over `k`. -/
theorem theorem_growth (P : SemialgPair KR) :
    limsupRoot P.moment = 0 ↔ ∃ m₀, ∀ m ≥ m₀, P.moment m = 0 := by
  refine ⟨fun h => ?_, limsupRoot_eventually_zero⟩
  obtain ⟨C, R, hR, hb⟩ := P.moment_bound
  obtain ⟨M, f, g, R', hn, hm, -⟩ := P.exists_nice
  obtain ⟨m₀, h₀⟩ := growth_nice thimbleThm hn fun ε hε => by
    obtain ⟨C', -, hC'⟩ := bound_of_limsupRoot_lt hb hR (h.trans_lt hε)
    exact ⟨C', fun m => by rw [hm]; exact hC' m⟩
  exact ⟨m₀, fun m hm' => by rw [← hm]; exact h₀ m hm'⟩

end SemialgMoments.K

end
