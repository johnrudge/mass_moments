module

public import SemialgMoments.Weighted
public import SemialgMoments.Thimble
public import Problem26.Thimble.E1

/-!
# Nice pairs, regions, and the data extracted from a thimble current

`Nice f g R`: one `SA ∅` pair with `f` bounded by `R` and `g` integrable.
`ThimbleThm`: the thimble theorem for nice pairs (proved in `Final.lean`).
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- A normalised semialgebraic pair: one term, `f` bounded, `g` integrable. -/
structure Nice {N : ℕ} (f g : (Fin N → ℝ) → ℂ) (R : ℝ) : Prop where
  sa_f : Geo.SA ∅ f
  sa_g : Geo.SA ∅ g
  bd : ∀ x, ‖f x‖ ≤ R
  int_g : Integrable g

namespace Nice
variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}
theorem meas_f (h : Nice f g R) : Measurable f := measurable_of_sa h.sa_f
theorem meas_g (h : Nice f g R) : Measurable g := measurable_of_sa h.sa_g
theorem nonneg (h : Nice f g R) : 0 ≤ R := (norm_nonneg _).trans (h.bd 0)
end Nice

/-- Moments of a one-term pair. -/
def mom {N : ℕ} (f g : (Fin N → ℝ) → ℂ) (m : ℕ) : ℂ := ∫ x, f x ^ m * g x

/-- `E` is an exceptional set, with radius `R'`, for the functional `ν`. -/
def IsExc (ν : (ℂ → ℂ) → ℂ) (E : Set ℂ) (R' : ℝ) : Prop :=
  E.Finite ∧ E ⊆ (KZ.Qbar : Set ℂ) ∧ 0 ≤ R' ∧
      ∀ a ω c : ℂ, a ∈ KZ.Qbar → ω ∈ KZ.Qbar → ω ≠ 0 → c ∈ KZ.Qbar →
        ‖c‖ * (‖ω‖ * (R' + ‖a‖) + 1) ≤ 1 / 2 → ∀ γ₁ γ₂ : ℝ, GoodAngles γ₁ γ₂ →
        (∀ s ∈ cReg a ω c γ₁ γ₂, s ∉ E) → HasThimble ν a ω c γ₁ γ₂

/-- The thimble theorem for nice pairs. -/
def ThimbleThm : Prop := ∀ (N : ℕ) (f g : (Fin N → ℝ) → ℂ) (R : ℝ), Nice f g R →
  ∃ (E : Set ℂ) (R' : ℝ), R ≤ R' ∧ IsExc (fun X => ∫ x, X (f x) * g x) E R'

theorem thimbleThm_of (hT : EtThimble) (h1 : EtKDFinite) (hD : PieceDecomp) : ThimbleThm := by
  intro N f g R h
  obtain ⟨E, R', hE, hEq, hR', hth⟩ := thimble_of_pieces hT h1 hD f g h.sa_f h.sa_g
    (fun m => integrable_pow_mul h.meas_f h.bd h.int_g m)
  refine ⟨E, max R R', le_max_left _ _, hE, hEq, hR'.trans (le_max_right _ _), ?_⟩
  intro a ω c ha hω hω0 hc hb
  refine hth a ω c ha hω hω0 hc (le_trans ?_ hb)
  gcongr
  exact le_max_right _ _

/-! ## Symmetric cones -/

theorem abs_arg_le_iff {β : ℝ} (h0 : 0 ≤ β) (hπ : β ≤ Real.pi) {s : ℂ} (hs : s ≠ 0) :
    |Complex.arg s| ≤ β ↔ Real.cos β * ‖s‖ ≤ s.re := by
  have hn : 0 < ‖s‖ := norm_pos_iff.2 hs
  rw [← Complex.norm_mul_cos_arg s, mul_comm (Real.cos β), mul_le_mul_iff_right₀ hn,
    ← Real.cos_abs (Complex.arg s)]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨h0, hπ⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi s⟩).symm

theorem abs_arg_lt_iff {β : ℝ} (h0 : 0 ≤ β) (hπ : β ≤ Real.pi) {s : ℂ} (hs : s ≠ 0) :
    |Complex.arg s| < β ↔ Real.cos β * ‖s‖ < s.re := by
  have hn : 0 < ‖s‖ := norm_pos_iff.2 hs
  rw [← Complex.norm_mul_cos_arg s, mul_comm (Real.cos β), mul_lt_mul_iff_right₀ hn,
    ← Real.cos_abs (Complex.arg s)]
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨h0, hπ⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi s⟩).symm

theorem mem_openCone_symm {β : ℝ} (h0 : 0 ≤ β) (hπ : β ≤ Real.pi) {s : ℂ} :
    s ∈ openCone (-β) β ↔ Real.cos β * ‖s‖ < s.re := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [openCone]
  · rw [← abs_arg_lt_iff h0 hπ hs, abs_lt]
    exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

theorem mem_closedCone_symm {β : ℝ} (h0 : 0 ≤ β) (hπ : β ≤ Real.pi) {s : ℂ} :
    s ∈ closedCone (-β) β ↔ s ≠ 0 ∧ Real.cos β * ‖s‖ ≤ s.re := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [closedCone]
  · rw [← abs_arg_le_iff h0 hπ hs, abs_le]
    exact Iff.rfl

/-- The angles `π / 2^k`. -/
def ang (k : ℕ) : ℝ := Real.pi / 2 ^ k

theorem ang_pos (k : ℕ) : 0 < ang k := by unfold ang; positivity
theorem ang_succ (k : ℕ) : ang (k + 1) = ang k / 2 := by unfold ang; rw [pow_succ]; field_simp
theorem ang_le {k : ℕ} (hk : 2 ≤ k) : ang k ≤ Real.pi / 4 := by
  unfold ang
  have : (2 : ℝ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have := Real.pi_pos
  gcongr
  norm_num at *; assumption

theorem exp_ang_mem (k : ℕ) : Complex.exp (ang k * Complex.I) ∈ KZ.Qbar := by
  refine mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2 ^ k) (by positivity) ?_)
  rw [← Complex.exp_nat_mul]
  have : ((2 ^ k : ℕ) : ℂ) * (ang k * Complex.I) = Real.pi * Complex.I := by
    unfold ang; push_cast; field_simp
  rw [this, Complex.exp_pi_mul_I]
  exact isAlgebraic_one.neg

theorem exp_neg_ang_mem (k : ℕ) : Complex.exp ((-ang k : ℝ) * Complex.I) ∈ KZ.Qbar := by
  have : Complex.exp ((-ang k : ℝ) * Complex.I) = (Complex.exp (ang k * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg]; push_cast; ring_nf
  rw [this]; exact inv_mem (exp_ang_mem k)

theorem goodAngles_ang {k : ℕ} (hk : 2 ≤ k) : GoodAngles (-ang k) (ang k) := by
  have h1 := ang_pos k
  have h2 := ang_le hk
  have h3 := Real.pi_pos
  exact ⟨by linarith, by linarith, by linarith, by linarith, exp_neg_ang_mem k, exp_ang_mem k⟩

theorem cos_ang_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.cos (ang k) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ang_pos k, Real.pi_pos],
    by linarith [ang_le hk, Real.pi_pos]⟩

theorem cos_ang_lt_one (k : ℕ) : Real.cos (ang k) < 1 := by
  have h := Real.strictAntiOn_cos (a := 0) (b := ang k) ⟨le_rfl, Real.pi_pos.le⟩
    ⟨(ang_pos k).le, ?_⟩ (ang_pos k)
  · simpa using h
  · unfold ang
    exact div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))

theorem cos_ang_lt_succ {k : ℕ} (hk : 2 ≤ k) : Real.cos (ang k) < Real.cos (ang (k + 1)) := by
  have h1 := ang_pos k
  have h2 := ang_le hk
  have h3 := Real.pi_pos
  rw [ang_succ]
  exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem tendsto_cos_ang : Tendsto (fun k => Real.cos (ang k)) atTop (𝓝 1) := by
  have h : Tendsto ang atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul Real.pi
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    unfold ang; rw [one_div, inv_pow]; rfl
  have := (Real.continuous_cos.tendsto 0).comp h
  rw [Real.cos_zero] at this
  exact this

theorem sa_cos_ang {X : Type*} [Geo.SACoord X] (k : ℕ) : Geo.SA ∅ (fun _ : X => Real.cos (ang k)) := by
  have hc : Geo.SA ∅ (fun _ : X => Complex.exp (ang k * Complex.I)) :=
    Geo.SA.const (Geo.SA.complex_alg (mem_algebraicClosure_iff.mp (exp_ang_mem k)))
  have : Geo.SA ∅ (fun _ : X => (Complex.exp (ang k * Complex.I)).re) := by sadef
  refine this.congr fun _ => ?_
  rw [Complex.exp_ofReal_mul_I_re]

theorem sa_qbar {X : Type*} [Geo.SACoord X] {z : ℂ} (hz : z ∈ KZ.Qbar) : Geo.SA ∅ (fun _ : X => z) :=
  Geo.SA.const (Geo.SA.complex_alg (mem_algebraicClosure_iff.mp hz))

/-! ## Regions -/

theorem one_add_mul_mob {c t : ℂ} (h : 1 - c * t ≠ 0) : 1 + c * mob c t = (1 - c * t)⁻¹ := by
  rw [mob]; apply eq_inv_of_mul_eq_one_left
  have : c * (t / (1 - c * t)) * (1 - c * t) = c * t := by
    rw [mul_assoc, div_mul_cancel₀ _ h]
  linear_combination this

theorem mob_div_one_add {c t : ℂ} (h : 1 - c * t ≠ 0) : mob c t / (1 + c * mob c t) = t := by
  rw [one_add_mul_mob h, mob, div_inv_eq_mul, div_mul_cancel₀ _ h]

theorem mob_of_div {c t : ℂ} (h : 1 + c * t ≠ 0) : mob c (t / (1 + c * t)) = t := by
  have h4 : 1 - c * (t / (1 + c * t)) = (1 + c * t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have : c * (t / (1 + c * t)) * (1 + c * t) = c * t := by rw [mul_assoc, div_mul_cancel₀ _ h]
    linear_combination -this
  rw [mob, h4, div_inv_eq_mul, div_mul_cancel₀ _ h]

theorem isPreconnected_reg {a ω c : ℂ} (hω : ω ≠ 0) {γ₁ γ₂ : ℝ} (h1 : -Real.pi ≤ γ₁)
    (h2 : γ₂ ≤ Real.pi) (hc : ∀ t ∈ openCone γ₁ γ₂, 1 + c * t ≠ 0) :
    IsPreconnected (reg a ω c γ₁ γ₂) := by
  have : reg a ω c γ₁ γ₂ = (fun t => a + ω⁻¹ * (t / (1 + c * t))) '' openCone γ₁ γ₂ := by
    ext s
    constructor
    · intro hs
      have hs' : mob c (ω * (s - a)) ∈ openCone γ₁ γ₂ := hs
      refine ⟨_, hs', ?_⟩
      have h0 : 1 - c * (ω * (s - a)) ≠ 0 := by
        intro h0
        rw [mob, h0, div_zero] at hs'
        exact hs'.1 rfl
      simp only
      rw [mob_div_one_add h0, inv_mul_cancel_left₀ hω]; ring
    · rintro ⟨t, ht, rfl⟩
      have h3 : ω * (a + ω⁻¹ * (t / (1 + c * t)) - a) = t / (1 + c * t) := by
        rw [add_sub_cancel_left, mul_inv_cancel_left₀ hω]
      simp only [reg, mem_ofPred_eq, h3, mob_of_div (hc t ht)]
      exact ht
  rw [this]
  refine (isPreconnected_openCone h1 h2).image _ ?_
  exact continuousOn_const.add (continuousOn_const.mul
    (continuousOn_id.div (by fun_prop) fun t ht => hc t ht))

/-- The part of the region where the continuation is seen to equal `Φ`. -/
def farPart (a ω c : ℂ) (γ₁ γ₂ R R₁ : ℝ) : Set ℂ :=
  reg a ω c γ₁ γ₂ ∩ {s | R < ‖s‖ ∧ (R₁ < ‖s‖ ∨ 3 / 4 < ‖c * (ω * (s - a))‖)}

/-- The data obtained from a thimble current. -/
theorem thimble_data {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ} (h : Nice f g R) {a ω c : ℂ}
    {γ₁ γ₂ : ℝ} (h2 : γ₂ ≤ Real.pi)
    (hth : HasThimble (fun X => ∫ x, X (f x) * g x) a ω c γ₁ γ₂) :
    ∃ (M : ℕ) (F G : (Fin M → ℝ) → ℂ) (R₁ : ℝ) (e : ℂ → ℂ), Geo.SA ∅ F ∧ Geo.SA ∅ G ∧
      (∀ K, IsCompact K → K ⊆ reg a ω c γ₁ γ₂ → IntegrableOn G (F ⁻¹' K)) ∧
      DifferentiableOn ℂ e (reg a ω c γ₁ γ₂) ∧
      EqOn e (Phi volume f g) (farPart a ω c γ₁ γ₂ R R₁) ∧
      ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ reg a ω c γ₁ γ₂ →
        (∫ s, φ s * Phi volume f g s) + (Real.pi : ℂ) * ∫ u, φ (F u) * G u = ∫ s, φ s * e s := by
  obtain ⟨M, F, G, hF, hG, hloc, hb, ⟨R₁, hR₁⟩, hR'⟩ := hth
  have hFm := measurable_of_sa hF
  have hGm := measurable_of_sa hG
  have hopen := isOpen_reg a ω c (γ₁ := γ₁) h2
  obtain ⟨e, he, hfar, hid⟩ := exists_continuation h.meas_f h.bd h.int_g hFm
    hGm.aestronglyMeasurable hopen hloc hb (V' := farPart a ω c γ₁ γ₂ R R₁)
    (hopen.inter ((isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_const continuous_norm).union
        (isOpen_lt continuous_const
          ((continuous_const.mul (continuous_const.mul (continuous_id.sub continuous_const))).norm)))))
    inter_subset_left (fun s hs => hs.2.1) (fun u hu hmem => by
      rcases hmem.2.2 with h3 | h3
      · exact absurd (hR₁ u hu) (not_le.2 h3)
      · exact absurd (hR' u hu) (not_le.2 h3))
  exact ⟨M, F, G, R₁, e, hF, hG, hloc, he, hfar, hid⟩

/-- Tame mass at the apex. -/
theorem tame_on {M : ℕ} {F G : (Fin M → ℝ) → ℂ} (hF : Geo.SA ∅ F) (hG : Geo.SA ∅ G) {a : ℂ}
    (ha : a ∈ KZ.Qbar) {S : Set ℂ} (hS : Geo.SA ∅ (fun s => s ∈ S)) {ρ : ℝ}
    (hSb : ∀ s ∈ S, ‖s - a‖ ≤ ρ)
    (hloc : ∀ r : ℝ, 0 < r → IntegrableOn G (F ⁻¹' (S ∩ {s | r ≤ ‖s - a‖}))) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ IntegrableOn (fun u => ‖F u - a‖ ^ (w₀ - 1) * ‖G u‖) (F ⁻¹' S) := by
  classical
  have hS' : Geo.SA ∅ (fun u => F u ∈ S) := hS.comp hF
  have haa := sa_qbar (X := Fin M → ℝ) ha
  let F₀ : (Fin M → ℝ) → ℂ := fun u => if F u ∈ S then F u - a else 0
  let G₀ : (Fin M → ℝ) → ℂ := fun u => if F u ∈ S then G u else 0
  have hF₀ : Geo.SA ∅ F₀ := by simp only [F₀]; sadef
  have hG₀ : Geo.SA ∅ G₀ := by simp only [G₀]; sadef
  have hSm : MeasurableSet (F ⁻¹' S) := by
    have h1 : Geo.SA ∅ (fun u => if F u ∈ S then (1 : ℂ) else 0) := by sadef
    have h2 := measurable_of_sa h1 (measurableSet_singleton (1 : ℂ))
    convert h2 using 1
    ext u
    simp only [mem_preimage, mem_singleton_iff]
    split_ifs with h <;> simp [h]
  obtain ⟨w₀, hw, hi⟩ := tameMass M F₀ G₀ ρ hF₀ hG₀ (measurable_of_sa hF₀) (measurable_of_sa hG₀)
    (fun u hu => by
      simp only [F₀, G₀] at hu ⊢
      split_ifs at hu ⊢ with h
      · exact hSb _ h
      · exact absurd rfl hu)
    (fun r hr => by
      have h1 : {u | r ≤ ‖F₀ u‖} = F ⁻¹' (S ∩ {s | r ≤ ‖s - a‖}) := by
        ext u
        simp only [F₀, mem_ofPred_eq, mem_preimage, mem_inter_iff]
        split_ifs with h
        · simp [h]
        · simp [h, hr]
      rw [h1]
      have hm : MeasurableSet (F ⁻¹' (S ∩ {s | r ≤ ‖s - a‖})) := by
        rw [← h1]
        exact measurableSet_le measurable_const (measurable_of_sa hF₀).norm
      refine (hloc r hr).congr_fun (fun u hu => ?_) hm
      simp only [G₀]; rw [ite_eq_left hu.1])
  refine ⟨w₀, hw, ?_⟩
  refine (hi.integrableOn (s := F ⁻¹' S)).congr_fun (fun u hu => ?_) hSm
  have hu' : F u ∈ S := hu
  simp only [F₀, G₀]; rw [ite_eq_left hu', ite_eq_left hu']

end SemialgMoments

end
