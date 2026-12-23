module

public import SemialgMoments.New.VolTameIntegral
public import SemialgMoments.New.VolTameZero

/-!
# Volumes of the members of a semialgebraic family

* `volumeTame`: for semialgebraic `A, B ⊆ ℝ^r × ℝ^N` and `c ∈ ℝ`, the set of the `t` with
  `vol A_t, vol B_t < ∞` and `vol A_t - vol B_t = c` is a null set or has an interior point.
* `volume_analytic`: `t ↦ vol A_t` is analytic near almost every `t` with `vol A_t < ∞`.
* `lemma_10_1'`, `family_ae'`: Lemma 10.3 and Proposition 10.2 of paper, without hypothesis.
-/

open MeasureTheory Set Filter Topology Problem26
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.Rect (BoxSpace box wide wideSlope wide_jac wide_chart wide_image
  measurable_box jac stretchSlope wide_sa)

@[expose] public section
noncomputable section

namespace SemialgMoments

namespace VolTame

variable {r N : ℕ}

open scoped Classical in
/-- The density on the unit cube which represents `vol A_t`. -/
def density (A : Set (Fin (r + N) → ℝ)) (t : Fin r → ℝ) (y : BoxSpace N) : ℝ :=
  if wide y ∈ fibre A t then |wideSlope y| else 0

theorem density_nonneg (A : Set (Fin (r + N) → ℝ)) (t : Fin r → ℝ) (y : BoxSpace N) :
    0 ≤ density A t y := by
  unfold density; split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem sa_fibre {A : Set (Fin (r + N) → ℝ)} (hA : SemialgSet A) :
    SA ∅ (fun q : (Fin r → ℝ) × (Fin N → ℝ) => q.2 ∈ fibre A q.1) := by
  refine (semialgSet_iff.1 hA).comp (f := fun q : (Fin r → ℝ) × (Fin N → ℝ) =>
    (Fin.append q.1 q.2 : Fin (r + N) → ℝ)) (SA.pi fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]; sadef
  · simp only [Fin.append_right]; sadef

theorem sa_density {A : Set (Fin (r + N) → ℝ)} (hA : SemialgSet A) :
    SA ∅ (fun q : (Fin r → ℝ) × BoxSpace N => density A q.1 q.2) := by
  classical
  unfold density
  refine SA.ite ((sa_fibre hA).comp (f := fun q : (Fin r → ℝ) × BoxSpace N => (q.1, wide q.2))
    (SA.self.fst.prod_mk (wide_sa.comp SA.self.snd))) ?_ SA.zero
  unfold wideSlope stretchSlope
  sadef

theorem volume_fibre_eq {A : Set (Fin (r + N) → ℝ)} (hA : SemialgSet A) (t : Fin r → ℝ) :
    volume (fibre A t) = ∫⁻ y in box, ENNReal.ofReal (density A t y) := by
  classical
  have hm : MeasurableSet (fibre A t) := measurableSet_of_sa (k := univ)
    ((sa_fibre hA).to_univ.comp (f := fun y => (t, y)) (SA.const_univ.prod_mk SA.self))
  rw [← lintegral_indicator_one hm, ← setLIntegral_univ, ← wide_image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurable_box
      (fun x hx => (wide_chart.deriv hx).hasFDerivAt.hasFDerivWithinAt) wide_chart.inj]
  refine setLIntegral_congr_fun measurable_box fun x hx => ?_
  have h1 : (fderiv ℝ (@wide N) x).det = wideSlope x := wide_jac hx
  simp only [h1, density, indicator_apply, Pi.one_apply]
  split_ifs <;> simp

/-- `t ↦ vol A_t` is analytic near a generic `t₀` with `vol A_{t₀} < ∞`. -/
theorem volume_generic {A : Set (Fin (r + N) → ℝ)} (hA : SemialgSet A) {t₀ : Fin r → ℝ}
    (h : Generic t₀) (hfin : volume (fibre A t₀) ≠ ⊤) :
    ∃ F : (Fin r → ℝ) → ℝ, AnalyticAt ℝ F t₀ ∧
      ∀ᶠ t in 𝓝 t₀, volume (fibre A t) ≠ ⊤ ∧ (volume (fibre A t)).toReal = F t := by
  rw [volume_fibre_eq hA] at hfin
  obtain ⟨F, hF, hF'⟩ := fibre_integral h (sa_density hA) (fun t y _ => density_nonneg A t y) hfin
  refine ⟨F, hF, hF'.mono fun t ht => ?_⟩
  rw [volume_fibre_eq hA, ht.2]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht.1⟩

/-- Near almost every `t₀` with `vol A_{t₀} < ∞` the volume of `A_t` is finite and analytic. -/
theorem volume_analytic {A : Set (Fin (r + N) → ℝ)} (hA : SemialgSet A) :
    ∀ᵐ t₀ : Fin r → ℝ, volume (fibre A t₀) ≠ ⊤ →
      AnalyticAt ℝ (fun t => (volume (fibre A t)).toReal) t₀ ∧
        ∀ᶠ t in 𝓝 t₀, volume (fibre A t) ≠ ⊤ := by
  filter_upwards [ae_generic] with t₀ h hfin
  obtain ⟨F, hF, hF'⟩ := volume_generic hA h hfin
  exact ⟨hF.congr (hF'.mono fun t ht => ht.2.symm), hF'.mono fun t ht => ht.1⟩

end VolTame

open VolTame in
/-- **Volumes in semialgebraic families.** For semialgebraic `A, B ⊆ ℝ^r × ℝ^N` and `c ∈ ℝ`, the set
of the `t` with `vol A_t, vol B_t < ∞` and `vol A_t - vol B_t = c` is a null set or has an interior
point. -/
theorem volumeTame (r : ℕ) : VolumeTame r := by
  intro N A B hA hB c Z
  rw [or_iff_not_imp_left]
  intro hZ
  have hZ' : volume (Z ∩ {t | Generic t}) ≠ 0 := by
    rwa [measure_inter_conull (by simpa only [ae_iff, compl_ofPred] using ae_generic)]
  obtain ⟨t₀, ⟨ht₀, hgen⟩, hpos⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hZ'
  obtain ⟨F, hF, hF'⟩ := volume_generic hA hgen ht₀.1
  obtain ⟨G, hG, hG'⟩ := volume_generic hB hgen ht₀.2.1
  have hnear := hF'.and hG'
  have hH : AnalyticAt ℝ (fun t => F t - G t - c) t₀ := (hF.sub hG).sub analyticAt_const
  rcases eventually_zero_or_null hH with h0 | ⟨U, hU, h0⟩
  · refine ⟨t₀, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [hnear, h0] with t h1 h2
    refine ⟨h1.1.1, h1.2.1, ?_⟩
    rw [h1.1.2, h1.2.2]
    linarith
  · exfalso
    have h1 : U ∩ {t | (volume (fibre A t) ≠ ⊤ ∧ (volume (fibre A t)).toReal = F t) ∧
        (volume (fibre B t) ≠ ⊤ ∧ (volume (fibre B t)).toReal = G t)} ∩ (Z ∩ {t | Generic t}) ∈
        𝓝[Z ∩ {t | Generic t}] t₀ :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hU hnear)) self_mem_nhdsWithin
    refine (hpos _ h1).ne' (measure_mono_null ?_ h0)
    rintro t ⟨⟨ht, h2⟩, h3, _⟩
    refine ⟨ht, ?_⟩
    have h4 := h3.2.2
    rw [h2.1.2, h2.2.2] at h4
    exact sub_eq_zero.2 h4

/-- **Lemma 10.3.** For almost every `t`, the number `1/π` is not in the ring of periods over the
field `𝐤_t`. -/
theorem lemma_10_1' {r : ℕ} :
    ∀ᵐ t : Fin r → ℝ, (Real.pi : ℂ)⁻¹ ∉ K.periodRing (paramField t) :=
  lemma_10_1 (volumeTame r)

/-- **Proposition 10.2.** If the mass of `{f_t ≠ 0}` is a semialgebraic function of `t` which is not
zero for almost every `t`, then for almost every `t` the moments do not vanish eventually. -/
theorem family_ae' {r : ℕ} (P : SemialgFamily r) (hs : SemialgFun fun t => P.mass t {0}ᶜ)
    (h0 : ∀ᵐ t : Fin r → ℝ, P.mass t {0}ᶜ ≠ 0) :
    ∀ᵐ t : Fin r → ℝ, ¬ ∃ m₀, ∀ m ≥ m₀, P.moment t m = 0 :=
  family_ae (volumeTame r) P hs h0

end SemialgMoments

end
