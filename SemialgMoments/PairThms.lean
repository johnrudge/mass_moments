module

public import SemialgMoments.Rational
public import SemialgMoments.Growth
public import Problem26.Main
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The theorems for semialgebraic pairs

`theorem_mass` (1.2), `corollary_alg` (1.3), `theorem_rational` (1.4), `proposition_sharp` (1.5),
`theorem_growth` (1.6, over `ℝ_alg`).
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## `1/π` is not a period -/

theorem inv_pi_not_mem : (Real.pi : ℂ)⁻¹ ∉ Problem26.KZ.periodRing := by
  intro h
  apply Problem26.inv_two_pi_I_not_mem
  have hq : ((2 * Complex.I)⁻¹ : ℂ) ∈ Problem26.KZ.periodRing :=
    qbar_mem_periodRing (inv_mem KZ.two_I_mem_Qbar)
  have : ((2 * Real.pi * Complex.I : ℂ))⁻¹ = (2 * Complex.I)⁻¹ * (Real.pi : ℂ)⁻¹ := by
    rw [← mul_inv]; congr 1; ring
  rw [this]; exact mul_mem hq h

/-- `ℚ̄ ∩ π𝒫 = 0`. -/
theorem eq_zero_of_piP {a : ℂ} (ha : a ∈ KZ.Qbar) (h : piP a) : a = 0 := by
  by_contra h0
  obtain ⟨p, hp, hap⟩ := h
  apply inv_pi_not_mem
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp0 : p ≠ 0 := by rintro rfl; exact h0 (by rw [hap, mul_zero])
  have : (Real.pi : ℂ)⁻¹ = a⁻¹ * p := by rw [hap]; field_simp
  rw [this]; exact mul_mem (qbar_mem_periodRing (inv_mem ha)) hp

/-! ## Theorem 1.2 -/

/-- **Theorem 1.2.** If the moments vanish for large `m`, then `μ(f ≠ 0)`, `μ(f = a)` for `a ≠ 0`,
and all moments `M_j`, `j ≥ 1`, lie in `π𝒫`. -/
theorem theorem_mass (P : SemialgPair) (h : ∃ m₀, ∀ m ≥ m₀, P.moment m = 0) :
    piP (P.mass {0}ᶜ) ∧ (∀ a ≠ 0, piP (P.mass {a})) ∧ ∀ j ≥ 1, piP (P.moment j) := by
  obtain ⟨M, f, g, R, hn, hm, hB⟩ := P.exists_nice
  obtain ⟨m₀, h⟩ := h
  obtain ⟨h1, h2, h3⟩ := mass_nice hn (m₀ := m₀) fun m hm' => by rw [hm]; exact h m hm'
  rw [hB _ (measurableSet_singleton _).compl] at h1
  exact ⟨h1, fun a ha => hB _ (measurableSet_singleton a) ▸ h2 a ha, fun j hj => hm j ▸ h3 j hj⟩

/-! ## Corollary 1.3 -/

/-- **Corollary 1.3**, first part. -/
theorem corollary_alg (P : SemialgPair) (h0 : P.mass {0}ᶜ ≠ 0) (halg : P.mass {0}ᶜ ∈ KZ.Qbar) :
    ∀ m₀, ∃ m ≥ m₀, P.moment m ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact h0 (eq_zero_of_piP halg (theorem_mass P hcon).1)

/-- **Corollary 1.3**, second part: a bounded semialgebraic function, non-zero almost everywhere, on
a semialgebraic set of non-zero algebraic volume has infinitely many non-zero moments. -/
theorem corollary_alg_set {n : ℕ} {A : Set (Fin n → ℝ)} (hA : SemialgSet A)
    (hvol : (volume A).toReal ≠ 0) (hvalg : IsAlgebraic ℚ (volume A).toReal)
    {f : (Fin n → ℝ) → ℂ} (hf : SemialgFun f) {R : ℝ} (hb : ∀ x ∈ A, ‖f x‖ ≤ R)
    (hne : ∀ᵐ x, x ∈ A → f x ≠ 0) :
    ∀ m₀, ∃ m ≥ m₀, ∫ x in A, f x ^ m ≠ 0 := by
  classical
  have hfs := semialgFun_iff.1 hf
  have hAs := semialgSet_iff.1 hA
  have hAm : MeasurableSet A := hAs.qf.measurableSet
  have hfm := measurable_of_sa hfs
  have hA' : volume A ≠ ⊤ := fun h => hvol (by rw [h]; rfl)
  let g : (Fin n → ℝ) → ℂ := A.indicator fun _ => 1
  have hgs : Geo.SA ∅ g := by
    have : g = fun x => if x ∈ A then 1 else 0 := by ext x; simp [g, indicator]
    rw [this]; sadef
  have hi : ∀ m : ℕ, (fun x => f x ^ m * g x) = A.indicator fun x => f x ^ m := fun m => by
    ext x; by_cases h : x ∈ A <;> simp [g, h]
  let P : SemialgPair :=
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
  obtain ⟨m, hm, hm'⟩ := corollary_alg P (by rw [hmass]; exact_mod_cast hvol) (by
    rw [hmass]; exact mem_algebraicClosure_iff.mpr (hvalg.algebraMap (A := ℂ))) m₀
  exact ⟨m, hm, hmom m ▸ hm'⟩

/-! ## Theorem 1.4 -/

/-- The germ of `P` at `∞` is the expansion of the rational function `r`:
`Σ_m M_m s^{-m-1} = r(s)` for large `|s|`. -/
def SemialgPair.GermIs (P : SemialgPair) (r : RatFunc ℂ) : Prop :=
  ∃ ρ : ℝ, ∀ s : ℂ, ρ < ‖s‖ →
    HasSum (fun m => P.moment m * s⁻¹ ^ (m + 1)) (r.eval (RingHom.id ℂ) s)

/-- **Theorem 1.4.** If the germ is rational, its poles are algebraic, and at each point `a` the
coefficients `c_{a,1} - μ(f = a)` and `c_{a,k}`, `k ≥ 2`, of the principal part are in `π𝒫`.
(`c k` is the coefficient of `(s-a)^{-k-1}`. By `exists_isPrincipalPart` a principal part exists at
every point.) -/
theorem theorem_rational (P : SemialgPair) (r : RatFunc ℂ) (h : P.GermIs r) :
    (∀ a, r.denom.eval a = 0 → a ∈ KZ.Qbar) ∧
    ∀ a c, IsPrincipalPart (fun s => r.eval (RingHom.id ℂ) s) a c →
      piP (c 0 - P.mass {a}) ∧ ∀ k ≥ 1, piP (c k) := by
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

/-- The unit disc, as a density on `ℂ`. -/
def disc (z : ℂ) : ℂ := (ball (0 : ℂ) 1).indicator (fun _ => 1) z

theorem integral_disc_pow {m : ℕ} (hm : 1 ≤ m) : ∫ z, z ^ m * disc z = 0 := by
  obtain ⟨u, hu, hum⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ m ≠ 1 := by
    refine ⟨Complex.exp ((1 / m : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
    rw [← Complex.exp_nat_mul]
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have : (m : ℂ) * (((1 / m : ℝ) : ℂ) * Complex.I) = (1 : ℝ) * Complex.I := by
      push_cast; field_simp
    rw [this]
    intro h
    have h1 := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h1
    exact Real.cos_one_pos.ne' (by linarith [Real.cos_one_le]) |>.elim
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
  have h1 := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => z ^ m * disc z)
  have h2 : ∀ z, (fun z => z ^ m * disc z) (e z) = u ^ m * (z ^ m * disc z) := by
    intro z
    have h3 : e z = u * z := rotation_apply _ _
    have h4 : disc (u * z) = disc z := by
      simp only [disc, indicator, mem_ball_zero_iff, norm_mul, hu, one_mul]
    simp only [h3, h4]; ring
  simp_rw [h2] at h1
  rw [integral_const_mul] at h1
  have h5 : (u ^ m - 1) * ∫ z, z ^ m * disc z = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 hum)

/-- **Proposition 1.5**, first part: every element of `π𝒫` is the total mass of a semialgebraic
pair with `M_m = 0` for `m ≥ 1` and `μ(f = 0) = 0`. -/
theorem proposition_sharp {c : ℂ} (hc : piP c) :
    ∃ P : SemialgPair, (∀ m ≥ 1, P.moment m = 0) ∧ P.mass {0} = 0 ∧ P.moment 0 = c := by
  classical
  obtain ⟨p, hp, rfl⟩ := hc
  rw [P26ThmZBridge.periodRing_eq] at hp
  obtain ⟨n, φ, hφ, hφi⟩ := exists_integrates hp
  let e := Complex.measurableEquivPi
  have he : MeasurePreserving e := Complex.volume_preserving_equiv_pi
  let z : (Fin 2 → ℝ) → ℂ := fun y => ⟨y 0, y 1⟩
  have hze : ∀ w, z (e w) = w := fun w => by
    apply Complex.ext <;> simp [z, e, Complex.measurableEquivPi_apply]
  have hzs : Geo.SA ∅ z := by simp only [z]; sadef
  let D : (Fin 2 → ℝ) → ℂ := fun y => if ‖z y‖ < 1 then 1 else 0
  have hD : ∀ w, D (e w) = disc w := fun w => by
    simp only [D, hze, disc, indicator, mem_ball_zero_iff]
  have hDs : Geo.SA ∅ D := by simp only [D]; sadef
  let f : (Fin (n + 2) → ℝ) → ℂ := fun x => z fun j => x (Fin.natAdd n j)
  let g : (Fin (n + 2) → ℝ) → ℂ := tensorF φ D
  have hfs : Geo.SA ∅ f :=
    hzs.comp (f := fun x : Fin (n + 2) → ℝ => fun j => x (Fin.natAdd n j))
      (Geo.SA.pi fun i => Geo.SA.self.app _)
  have hgs : Geo.SA ∅ g := by simp only [g, tensorF]; sadef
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
  let P : SemialgPair :=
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

theorem moment_zero_eq (P : SemialgPair) : P.moment 0 = P.mass {0} + P.mass {0}ᶜ := by
  simp only [SemialgPair.moment, SemialgPair.mass, ← Finset.sum_add_distrib, pow_zero, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := P.integrable i 0
  simp only [pow_zero, one_mul] at hi
  rw [preimage_compl]
  exact (integral_add_compl (measurable_of_sa (semialgFun_iff.1 (P.semialg_f i))
    (measurableSet_singleton 0)) hi).symm

/-- **Proposition 1.5**, second part: the equivalence with `1/π ∈ 𝒫` (no use of `1/π ∉ 𝒫`). -/
theorem proposition_sharp_iff : (Real.pi : ℂ)⁻¹ ∈ Problem26.KZ.periodRing ↔
    ∃ P : SemialgPair, (∀ m ≥ 1, P.moment m = 0) ∧ P.mass {0}ᶜ = 1 := by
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

/-! ## Theorem 1.8 over `ℝ_alg` -/

/-- `limsup |M_m|^{1/m}`. -/
def limsupRoot (M : ℕ → ℂ) : ℝ := limsup (fun m : ℕ => ‖M m‖ ^ (1 / (m : ℝ))) atTop

theorem isBoundedUnder_root {M : ℕ → ℂ} {C R : ℝ} (hM : ∀ m, ‖M m‖ ≤ C * R ^ m) (hR : 0 ≤ R) :
    IsBoundedUnder (· ≤ ·) atTop fun m : ℕ => ‖M m‖ ^ (1 / (m : ℝ)) := by
  refine ⟨max C 1 * R, eventually_map.2 ?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  calc ‖M m‖ ^ (1 / (m : ℝ)) ≤ (max C 1 * R ^ m) ^ (1 / (m : ℝ)) := by
        refine Real.rpow_le_rpow (norm_nonneg _) ((hM m).trans ?_) (by positivity)
        gcongr; exact le_max_left _ _
    _ = max C 1 ^ (1 / (m : ℝ)) * R := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hR,
          mul_one_div_cancel hm0, Real.rpow_one]
    _ ≤ max C 1 ^ (1 : ℝ) * R := by
        gcongr
        rw [div_le_one (by linarith)]; exact hm1
    _ = _ := by rw [Real.rpow_one]

theorem limsupRoot_nonneg {M : ℕ → ℂ} {C R : ℝ} (hM : ∀ m, ‖M m‖ ≤ C * R ^ m) (hR : 0 ≤ R) :
    0 ≤ limsupRoot M :=
  le_limsup_of_frequently_le (Frequently.of_forall fun m => by positivity)
    (isBoundedUnder_root hM hR)

/-- `limsup |M_m|^{1/m} < ε` gives `|M_m| ≤ C ε^m`. -/
theorem bound_of_limsupRoot_lt {M : ℕ → ℂ} {C R : ℝ} (hM : ∀ m, ‖M m‖ ≤ C * R ^ m) (hR : 0 ≤ R)
    {ε : ℝ} (hε : limsupRoot M < ε) : ∃ C', 0 < C' ∧ ∀ m, ‖M m‖ ≤ C' * ε ^ m := by
  have hε0 : 0 < ε := (limsupRoot_nonneg hM hR).trans_lt hε
  have h1 := eventually_lt_of_limsup_lt hε (isBoundedUnder_root hM hR)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 1))
  have hpos : ∀ m, 0 ≤ ‖M m‖ * (ε ^ m)⁻¹ := fun m => by positivity
  refine ⟨1 + ∑ m ∈ Finset.range m₁, ‖M m‖ * (ε ^ m)⁻¹,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun m _ => hpos m), fun m => ?_⟩
  rcases lt_or_ge m m₁ with h | h
  · have h2 := Finset.single_le_sum (f := fun m => ‖M m‖ * (ε ^ m)⁻¹) (fun m _ => hpos m)
      (Finset.mem_range.2 h)
    calc ‖M m‖ = ‖M m‖ * (ε ^ m)⁻¹ * ε ^ m := by field_simp
      _ ≤ _ := by gcongr; linarith
  · obtain ⟨h2, h3⟩ := hm₁ m h
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have h4 : ‖M m‖ ≤ ε ^ m := by
      have := pow_le_pow_left₀ (by positivity) h2.le m
      rwa [← Real.rpow_natCast (‖M m‖ ^ (1 / (m : ℝ))), ← Real.rpow_mul (norm_nonneg _),
        one_div_mul_cancel hm0, Real.rpow_one] at this
    refine h4.trans (le_mul_of_one_le_left (by positivity) ?_)
    linarith [Finset.sum_nonneg (s := Finset.range m₁) fun m _ => hpos m]

theorem limsupRoot_eventually_zero {M : ℕ → ℂ} (h : ∃ m₀, ∀ m ≥ m₀, M m = 0) : limsupRoot M = 0 := by
  obtain ⟨m₀, h⟩ := h
  have : (fun m : ℕ => ‖M m‖ ^ (1 / (m : ℝ))) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop (max m₀ 1)] with m hm
    have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
    rw [h m ((le_max_left _ _).trans hm), norm_zero, Real.zero_rpow]
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity
  rw [limsupRoot, limsup_congr this, limsup_const]

/-- The moments of a semialgebraic pair grow at most exponentially. -/
theorem SemialgPair.moment_bound (P : SemialgPair) :
    ∃ C R : ℝ, 0 ≤ R ∧ ∀ m, ‖P.moment m‖ ≤ C * R ^ m := by
  obtain ⟨M, f, g, R, hn, hm, -⟩ := P.exists_nice
  refine ⟨∫ x, ‖g x‖, R, hn.nonneg, fun m => ?_⟩
  rw [← hm m, mul_comm]
  exact norm_moment_le hn.meas_f hn.bd hn.int_g m

/-- **Theorem 1.8** for functions semialgebraic over `ℝ_alg`. -/
theorem theorem_growth (P : SemialgPair) :
    limsupRoot P.moment = 0 ↔ ∃ m₀, ∀ m ≥ m₀, P.moment m = 0 := by
  refine ⟨fun h => ?_, limsupRoot_eventually_zero⟩
  obtain ⟨C, R, hR, hb⟩ := P.moment_bound
  obtain ⟨M, f, g, R', hn, hm, -⟩ := P.exists_nice
  obtain ⟨m₀, h₀⟩ := growth_nice thimbleThm hn fun ε hε => by
    obtain ⟨C', -, hC'⟩ := bound_of_limsupRoot_lt hb hR (h.trans_lt hε)
    exact ⟨C', fun m => by rw [hm]; exact hC' m⟩
  exact ⟨m₀, fun m hm' => by rw [← hm]; exact h₀ m hm'⟩

end SemialgMoments

end
