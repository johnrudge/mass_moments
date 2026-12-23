module

public import SemialgMoments.Region
public import SemialgMoments.R.Base
public import SemialgMoments.R.Thimble
public import SemialgMoments.R.ThimbleE1

/-! Real-parameter version (`SA univ` in place of `SA ∅`, real in place of rational or algebraic
coefficients) of the relevant part of `SemialgMoments.Region`. -/

open MeasureTheory Metric Set Filter Topology
open_orig Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section
noncomputable section

namespace SemialgMoments.R

/-- A normalised semialgebraic pair: one term, `f` bounded, `g` integrable. -/
structure Nice {N : ℕ} (f g : (Fin N → ℝ) → ℂ) (R : ℝ) : Prop where
  sa_f : Geo.SA Set.univ f
  sa_g : Geo.SA Set.univ g
  bd : ∀ x, ‖f x‖ ≤ R
  int_g : Integrable g

namespace Nice
variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}
theorem meas_f (h : Nice f g R) : Measurable f := measurable_of_sa h.sa_f
theorem meas_g (h : Nice f g R) : Measurable g := measurable_of_sa h.sa_g
theorem nonneg (h : Nice f g R) : 0 ≤ R := (norm_nonneg _).trans (h.bd 0)
end Nice

/-- `E` is an exceptional set, with radius `R'`, for the functional `ν`. -/
def IsExc (ν : (ℂ → ℂ) → ℂ) (E : Set ℂ) (R' : ℝ) : Prop :=
  E.Finite ∧ E ⊆ (Qb : Set ℂ) ∧ 0 ≤ R' ∧
      ∀ a ω c : ℂ, a ∈ Qb → ω ∈ Qb → ω ≠ 0 → c ∈ Qb →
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

theorem exp_ang_mem (k : ℕ) : Complex.exp (ang k * Complex.I) ∈ Qb := mem_Qb _

theorem exp_neg_ang_mem (k : ℕ) : Complex.exp ((-ang k : ℝ) * Complex.I) ∈ Qb := mem_Qb _

theorem goodAngles_ang {k : ℕ} (hk : 2 ≤ k) : GoodAngles (-ang k) (ang k) := by
  have h1 := ang_pos k
  have h2 := ang_le hk
  have h3 := Real.pi_pos
  exact ⟨by linarith, by linarith, by linarith, by linarith, exp_neg_ang_mem k, exp_ang_mem k⟩

theorem sa_cos_ang {X : Type*} [Geo.SACoord X] (k : ℕ) : Geo.SA Set.univ (fun _ : X => Real.cos (ang k)) := by
  have hc : Geo.SA Set.univ (fun _ : X => Complex.exp (ang k * Complex.I)) :=
    Geo.SA.const (constC _)
  have : Geo.SA Set.univ (fun _ : X => (Complex.exp (ang k * Complex.I)).re) := by sadef
  refine this.congr fun _ => ?_
  rw [Complex.exp_ofReal_mul_I_re]

theorem sa_qbar {X : Type*} [Geo.SACoord X] {z : ℂ} (hz : z ∈ Qb) : Geo.SA Set.univ (fun _ : X => z) :=
  Geo.SA.const (constC _)

/-! ## Regions -/

/-- The data obtained from a thimble current. -/
theorem thimble_data {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ} (h : Nice f g R) {a ω c : ℂ}
    {γ₁ γ₂ : ℝ} (h2 : γ₂ ≤ Real.pi)
    (hth : HasThimble (fun X => ∫ x, X (f x) * g x) a ω c γ₁ γ₂) :
    ∃ (M : ℕ) (F G : (Fin M → ℝ) → ℂ) (R₁ : ℝ) (e : ℂ → ℂ), Geo.SA Set.univ F ∧ Geo.SA Set.univ G ∧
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
theorem tame_on {M : ℕ} {F G : (Fin M → ℝ) → ℂ} (hF : Geo.SA Set.univ F) (hG : Geo.SA Set.univ G) {a : ℂ}
    (ha : a ∈ Qb) {S : Set ℂ} (hS : Geo.SA Set.univ (fun s => s ∈ S)) {ρ : ℝ}
    (hSb : ∀ s ∈ S, ‖s - a‖ ≤ ρ)
    (hloc : ∀ r : ℝ, 0 < r → IntegrableOn G (F ⁻¹' (S ∩ {s | r ≤ ‖s - a‖}))) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ IntegrableOn (fun u => ‖F u - a‖ ^ (w₀ - 1) * ‖G u‖) (F ⁻¹' S) := by
  classical
  have hS' : Geo.SA Set.univ (fun u => F u ∈ S) := hS.comp hF
  have haa := sa_qbar (X := Fin M → ℝ) ha
  let F₀ : (Fin M → ℝ) → ℂ := fun u => if F u ∈ S then F u - a else 0
  let G₀ : (Fin M → ℝ) → ℂ := fun u => if F u ∈ S then G u else 0
  have hF₀ : Geo.SA Set.univ F₀ := by simp only [F₀]; sadef
  have hG₀ : Geo.SA Set.univ G₀ := by simp only [G₀]; sadef
  have hSm : MeasurableSet (F ⁻¹' S) := by
    have h1 : Geo.SA Set.univ (fun u => if F u ∈ S then (1 : ℂ) else 0) := by sadef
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

end SemialgMoments.R

end
