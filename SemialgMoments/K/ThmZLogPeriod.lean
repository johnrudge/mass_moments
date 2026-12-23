module

public import Problem26.ThmZ.LogPeriod
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZLogStmt
public import SemialgMoments.K.ThmZMeas

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.LogPeriod`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo
open_orig OAI.NumberTheory.Transcendence.Rect

variable {N k : ℕ}

lemma sa_Gs {m h : BoxSpace N → ℝ} (hm : SA kk m) (hh : SA kk h) : SA kk (Gs (k := k) m h) := by
  unfold Gs Gp kap
  simp only [box, mem_univ_pi, mem_Ioo]
  sadef

lemma measurable_Gp {m h : BoxSpace N → ℝ} (hm : SA kk m) (hh : SA kk h) :
    Measurable (Gp (k := k) m h) := by
  have : Gp (k := k) m h = Gs m h ∘ (KZ.splitCoords N k).symm := by
    rw [Gs_eq]; funext p; simp
  rw [this]
  exact (sa_measurable (sa_Gs hm hh)).comp (KZ.splitCoords N k).symm.measurable

/-- **`LogPeriodClaim` holds** (cube paper, Lemma 7.4). -/
theorem logPeriodClaim : LogPeriodClaim := by
  intro N k m h hm hh hpos hi
  have hint : Integrable (Gp (k := k) m h) ((volume : Measure (BoxSpace N)).prod volume) := by
    rw [integrable_prod_iff (measurable_Gp hm hh).aestronglyMeasurable]
    refine ⟨Eventually.of_forall (Gp_slice_integrable hpos), ?_⟩
    simp_rw [Gp_slice_norm hpos]
    exact (integrable_indicator_iff open_box.measurableSet).2 hi.norm
  have hval : ∫ p, Gp (k := k) m h p ∂((volume : Measure (BoxSpace N)).prod volume) =
      ∫ x in box, Real.log (m x) ^ k * h x := by
    rw [integral_prod _ hint]
    simp_rw [Gp_slice_integral hpos]
    exact integral_indicator open_box.measurableSet
  have hGs : Integrable (Gs (k := k) m h) := by
    rw [Gs_eq]
    exact ((KZ.splitCoords_mp N k).integrable_comp_emb
      (KZ.splitCoords N k).measurableEmbedding).2 hint
  have hGv : ∫ z, Gs (k := k) m h z = ∫ x in box, Real.log (m x) ^ k * h x := by
    rw [Gs_eq, ← hval]
    exact (KZ.splitCoords_mp N k).integral_comp' (Gp m h)
  rw [← hGv]
  exact (isPeriod_integral (sa_Gs hm hh) hGs).mem

end SemialgMoments.K.ThmZ
