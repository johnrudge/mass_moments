module

public import Problem26.ThmZ.LogStmt
public import Problem26.ThmZ.Meas

/-!
# Integrals with powers of logarithms are periods (paper, Lemma 7.4)

For `y > 0`, `log y = ∫ κ(y,τ) dτ` with `κ(y,τ) = 1/τ` on `(1,y)`, `-1/τ` on `(y,1)`, `0` else.
Hence `∫_box (log m)^k h = ∫_{Space (N+k)} G` with the SA integrand
`G(x,τ) = 1_box(x) h(x) ∏ κ(m x, τᵢ)` (Fubini), a period by `KZ.isRealPeriodIn_integral`.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo

/-- Kernel with `∫ κ(y,τ) dτ = log y`. -/
def kap (y τ : ℝ) : ℝ :=
  if 1 < τ ∧ τ < y then τ⁻¹ else if y < τ ∧ τ < 1 then -τ⁻¹ else 0

lemma kap_eq_of_one_le {y : ℝ} (hy : 1 ≤ y) : kap y = (Ioo 1 y).indicator (fun τ => τ⁻¹) := by
  funext τ
  simp only [kap, indicator, mem_Ioo]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; linarith [h2.1, h2.2])

lemma kap_eq_of_lt_one {y : ℝ} (hy : y < 1) : kap y = (Ioo y 1).indicator (fun τ => -τ⁻¹) := by
  funext τ
  simp only [kap, indicator, mem_Ioo]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; linarith [h1.1, h1.2])

lemma integrableOn_inv_Ioo {a b : ℝ} (ha : 0 < a) : IntegrableOn (fun τ : ℝ => τ⁻¹) (Ioo a b) := by
  refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioo_subset_Icc_self
  exact continuousOn_inv₀.mono fun τ hτ => (lt_of_lt_of_le ha hτ.1).ne'

lemma integral_inv_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ τ in Ioo a b, τ⁻¹ = Real.log (b / a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]

lemma kap_integrable {y : ℝ} (hy : 0 < y) : Integrable (kap y) := by
  rcases le_or_gt 1 y with h | h
  · rw [kap_eq_of_one_le h, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_inv_Ioo one_pos
  · rw [kap_eq_of_lt_one h, integrable_indicator_iff measurableSet_Ioo]
    exact (integrableOn_inv_Ioo hy).neg

lemma kap_integral {y : ℝ} (hy : 0 < y) : ∫ τ, kap y τ = Real.log y := by
  rcases le_or_gt 1 y with h | h
  · rw [kap_eq_of_one_le h, integral_indicator measurableSet_Ioo, integral_inv_Ioo one_pos h,
      div_one]
  · rw [kap_eq_of_lt_one h, integral_indicator measurableSet_Ioo, integral_neg,
      integral_inv_Ioo hy h.le, Real.log_div one_ne_zero hy.ne', Real.log_one]
    ring

lemma kap_integral_abs {y : ℝ} (hy : 0 < y) : ∫ τ, |kap y τ| = |Real.log y| := by
  rcases le_or_gt 1 y with h | h
  · have : (fun τ => |kap y τ|) = kap y := by
      funext τ
      rw [kap_eq_of_one_le h]
      simp only [indicator, mem_Ioo]
      split_ifs with h1
      · exact abs_of_pos (inv_pos.2 (by linarith [h1.1]))
      · simp
    rw [this, kap_integral hy, abs_of_nonneg (Real.log_nonneg h)]
  · have : (fun τ => |kap y τ|) = (Ioo y 1).indicator (fun τ => τ⁻¹) := by
      funext τ
      rw [kap_eq_of_lt_one h]
      simp only [indicator, mem_Ioo]
      split_ifs with h1
      · rw [abs_neg]; exact abs_of_pos (inv_pos.2 (by linarith [h1.1]))
      · simp
    rw [this, integral_indicator measurableSet_Ioo, integral_inv_Ioo hy h.le,
      Real.log_div one_ne_zero hy.ne', Real.log_one, abs_of_neg (Real.log_neg hy h)]
    ring

variable {N k : ℕ}

open Classical in
/-- Integrand on the product. -/
def Gp (m h : BoxSpace N → ℝ) (p : BoxSpace N × (Fin k → ℝ)) : ℝ :=
  if p.1 ∈ (box : Set (BoxSpace N)) then h p.1 * ∏ i, kap (m p.1) (p.2 i) else 0

/-- Integrand on `Space (N+k)`. -/
def Gs (m h : BoxSpace N → ℝ) (z : Fin (N + k) → ℝ) : ℝ :=
  Gp m h ((fun i => z (Fin.castAdd k i)), (fun j => z (Fin.natAdd N j)))

lemma Gs_eq (m h : BoxSpace N → ℝ) :
    Gs (k := k) m h = Gp m h ∘ KZ.splitCoords N k := by
  funext z
  rfl

lemma sa_Gs {m h : BoxSpace N → ℝ} (hm : SA ∅ m) (hh : SA ∅ h) : SA ∅ (Gs (k := k) m h) := by
  unfold Gs Gp kap
  simp only [box, mem_univ_pi, mem_Ioo]
  sadef

lemma measurable_Gp {m h : BoxSpace N → ℝ} (hm : SA ∅ m) (hh : SA ∅ h) :
    Measurable (Gp (k := k) m h) := by
  have : Gp (k := k) m h = Gs m h ∘ (KZ.splitCoords N k).symm := by
    rw [Gs_eq]; funext p; simp
  rw [this]
  exact (sa_measurable (sa_Gs hm hh)).comp (KZ.splitCoords N k).symm.measurable

lemma Gp_slice_integrable {m h : BoxSpace N → ℝ} (hpos : ∀ x ∈ (box : Set (BoxSpace N)), 0 < m x)
    (x : BoxSpace N) : Integrable (fun τ : Fin k → ℝ => Gp m h (x, τ)) := by
  by_cases hx : x ∈ (box : Set (BoxSpace N))
  · simp only [Gp, hx, ite_true]
    exact (Integrable.fintype_prod (f := fun _ => kap (m x))
      (μ := fun _ => (volume : Measure ℝ)) (fun _ => kap_integrable (hpos x hx))).const_mul _
  · simp [Gp, hx]

lemma Gp_slice_norm {m h : BoxSpace N → ℝ} (hpos : ∀ x ∈ (box : Set (BoxSpace N)), 0 < m x)
    (x : BoxSpace N) : ∫ τ : Fin k → ℝ, ‖Gp m h (x, τ)‖ =
      (box : Set (BoxSpace N)).indicator (fun x => ‖Real.log (m x) ^ k * h x‖) x := by
  by_cases hx : x ∈ (box : Set (BoxSpace N))
  · simp only [Gp, hx, ite_true, indicator_of_mem hx, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    rw [integral_const_mul]
    have := integral_fintype_prod_eq_prod (μ := fun _ : Fin k => (volume : Measure ℝ))
      (fun _ τ => |kap (m x) τ|)
    rw [show (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ => volume) from rfl, this]
    simp only [kap_integral_abs (hpos x hx), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, abs_pow]
    ring
  · simp [Gp, hx]

lemma Gp_slice_integral {m h : BoxSpace N → ℝ} (hpos : ∀ x ∈ (box : Set (BoxSpace N)), 0 < m x)
    (x : BoxSpace N) : ∫ τ : Fin k → ℝ, Gp m h (x, τ) =
      (box : Set (BoxSpace N)).indicator (fun x => Real.log (m x) ^ k * h x) x := by
  by_cases hx : x ∈ (box : Set (BoxSpace N))
  · simp only [Gp, hx, ite_true, indicator_of_mem hx]
    rw [integral_const_mul]
    have := integral_fintype_prod_eq_prod (μ := fun _ : Fin k => (volume : Measure ℝ))
      (fun _ τ => kap (m x) τ)
    rw [show (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ => volume) from rfl, this]
    simp only [kap_integral (hpos x hx), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · simp [Gp, hx]

/-- **`LogPeriodClaim` holds** (paper, Lemma 7.4). -/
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
  exact KZ.IsRealPeriod.mem ⟨_, KZ.isRealPeriodIn_integral (sa_Gs hm hh) hGs⟩

end Problem26.ThmZ
