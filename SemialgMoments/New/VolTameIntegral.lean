module

public import SemialgMoments.New.VolTameUnit
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CertIntegral

/-!
# Fibre integrals are analytic at generic parameters

`fibre_integral`: let `g(t,y) ≥ 0` be semialgebraic over `∅` on `ℝ^r × (0,1)^n` and let `t₀` be
generic. If `∫ g(t₀,y) dy < ∞`, then near `t₀` the integral `∫ g(t,y) dy` is finite and is an
analytic function of `t`.

The rectilinearisation theorem is applied at `t₀` only, over the field `𝐤_{t₀}`. All properties of
the charts which are used are first order, so they hold for the parameters near `t₀` as well.
-/

open MeasureTheory Set Filter Topology Problem26
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.Rect (BoxSpace box tile box_tile compact_tile mem_tile open_box
  mem_box laur laur_pos jac MapBox measurable_box Pole)
open scoped ContDiff

@[expose] public section
noncomputable section

namespace SemialgMoments.VolTame

variable {r n : ℕ} {t₀ : Fin r → ℝ}

theorem sa_box {k : Set ℝ} : SA k (fun y : BoxSpace n => y ∈ (box : Set (BoxSpace n))) := by
  simp only [mem_box, mem_Ioo]
  sadef

/-! ## Derivatives, as a first-order condition -/

/-- The linear map with matrix `M`. -/
def toCLM (M : Fin n → Fin n → ℝ) : BoxSpace n →L[ℝ] BoxSpace n :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of M))

theorem toCLM_apply (M : Fin n → Fin n → ℝ) (x : BoxSpace n) :
    toCLM M x = fun a => ∑ b, M a b * x b := by
  ext a; simp [toCLM, Matrix.mulVec, dotProduct]

theorem exists_toCLM (L : BoxSpace n →L[ℝ] BoxSpace n) : ∃ M, toCLM M = L :=
  ⟨LinearMap.toMatrix' (L : BoxSpace n →ₗ[ℝ] BoxSpace n), by
    ext x : 1
    simp only [toCLM, Matrix.of]
    exact congrArg (fun (l : BoxSpace n →ₗ[ℝ] BoxSpace n) => l x) (Matrix.toLin'_toMatrix' _)⟩

theorem det_toCLM (M : Fin n → Fin n → ℝ) : (toCLM M).det = (Matrix.of M).det := by
  rw [toCLM, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']

/-- `M` is the derivative of `f` at `y`. -/
def IsDeriv (f : MapBox n) (y : BoxSpace n) (M : Fin n → Fin n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z : BoxSpace n, dist z y < δ →
    dist (f z) (fun a => f y a + ∑ b, M a b * (z b - y b)) ≤ ε * dist z y

theorem isDeriv_iff {f : MapBox n} {y : BoxSpace n} {M : Fin n → Fin n → ℝ} :
    IsDeriv f y M ↔ HasFDerivAt f (toCLM M) y := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  unfold IsDeriv
  refine forall_congr' fun ε => imp_congr_right fun _ => ?_
  rw [Metric.eventually_nhds_iff]
  refine exists_congr fun δ => and_congr_right fun _ => forall_congr' fun z =>
    imp_congr_right fun _ => ?_
  have h : (fun a => f y a + ∑ b, M a b * (z b - y b)) = f y + toCLM M (z - y) := by
    rw [toCLM_apply]; rfl
  rw [h, dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub]

/-! ## Integration against a monomial -/

/-- Lebesgue measure on the open cube, as a measure on the closed cube. -/
def tileMeasure (n : ℕ) : Measure (tile : Set (BoxSpace n)) :=
  (volume.restrict (box : Set (BoxSpace n))).comap (↑)

theorem lintegral_tileMeasure (f : BoxSpace n → ENNReal) :
    ∫⁻ y : (tile : Set (BoxSpace n)), f y ∂(tileMeasure n) = ∫⁻ y in box, f y := by
  have hm : MeasurableSet (tile : Set (BoxSpace n)) := compact_tile.isClosed.measurableSet
  rw [tileMeasure, lintegral_subtype_comap hm f, Measure.restrict_restrict hm,
    inter_eq_right.2 box_tile]

instance : IsFiniteMeasure (tileMeasure n) := ⟨by
  have h := lintegral_tileMeasure (n := n) fun _ => 1
  rw [lintegral_one, setLIntegral_one] at h
  rw [h]
  exact (measure_mono box_tile).trans_lt compact_tile.measure_lt_top⟩

/-- `φ ↦ ∫ w φ` on `C([0,1]^n)`. -/
def weightedIntegral (w : C((tile : Set (BoxSpace n)), ℝ)) :
    C((tile : Set (BoxSpace n)), ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∫ y, (w * φ) y ∂(tileMeasure n)
      map_add' := fun φ ψ => by
        rw [← integral_add]
        · simp [mul_add]
        · exact (w * φ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        · exact (w * ψ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, ← integral_smul]
        simp }
    (‖w‖ * (tileMeasure n).real univ) fun φ => by
      have h := norm_integral_le_of_norm_le_const (μ := tileMeasure n) (f := fun y => (w * φ) y)
        (C := ‖w‖ * ‖φ‖) (Eventually.of_forall fun y =>
          ((w * φ).norm_coe_le_norm y).trans (norm_mul_le _ _))
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      linarith

theorem weightedIntegral_apply (w φ : C((tile : Set (BoxSpace n)), ℝ)) :
    weightedIntegral w φ = ∫ y, w y * φ y ∂(tileMeasure n) := rfl

theorem lintegral_weighted (w φ : C((tile : Set (BoxSpace n)), ℝ)) {f : BoxSpace n → ℝ}
    (hf : ∀ y : (tile : Set (BoxSpace n)), (y : BoxSpace n) ∈ box → f y = w y * φ y)
    (hpos : ∀ y ∈ box, 0 ≤ f y) :
    0 ≤ weightedIntegral w φ ∧
      ∫⁻ y in box, ENNReal.ofReal (f y) = ENNReal.ofReal (weightedIntegral w φ) := by
  have hbox : ∀ᵐ y : (tile : Set (BoxSpace n)) ∂(tileMeasure n), (y : BoxSpace n) ∈ box := by
    rw [ae_iff]
    have hm : MeasurableSet {y : (tile : Set (BoxSpace n)) | ¬ (y : BoxSpace n) ∈ box} :=
      (measurable_subtype_coe measurable_box).compl
    have h := lintegral_tileMeasure (n := n) (boxᶜ.indicator fun _ => 1)
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurable_box
      fun y hy => indicator_of_notMem (by simpa using hy) _] at h
    simp only [lintegral_zero] at h
    rw [← lintegral_indicator_one hm, ← h]
    rfl
  have h0 : 0 ≤ᵐ[tileMeasure n] fun y => (w * φ) y := by
    filter_upwards [hbox] with y hy
    have := hpos y hy
    rw [hf y hy] at this
    simpa using this
  refine ⟨integral_nonneg_of_ae h0, ?_⟩
  rw [← lintegral_tileMeasure (fun y => ENNReal.ofReal (f y))]
  change _ = ENNReal.ofReal (∫ y, (w * φ) y ∂(tileMeasure n))
  rw [ofReal_integral_eq_lintegral_ofReal
    ((w * φ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) h0]
  refine lintegral_congr_ae ?_
  filter_upwards [hbox] with y hy
  rw [hf y hy]; rfl

/-- A monomial with non-negative exponents, as a continuous function on the closed cube. -/
def monomialC {d : Fin n → ℤ} (hd : 0 ≤ d) : C((tile : Set (BoxSpace n)), ℝ) :=
  ⟨fun y => laur d y, by
    unfold laur
    refine continuous_finsetProd _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).zpow₀ _ fun _ => .inr (hd i)⟩

theorem monomialC_apply {d : Fin n → ℤ} (hd : 0 ≤ d) (y : (tile : Set (BoxSpace n))) :
    monomialC hd y = laur d y := rfl

/-! ## The main statement -/

theorem measurableSet_of_sa {k : Set ℝ} {s : Set (BoxSpace n)} (hs : SA k (fun y => y ∈ s)) :
    MeasurableSet s := hs.qf.measurableSet

theorem volume_zero_of_sa {k : Set ℝ} {s : Set (BoxSpace n)} (hs : SA k (fun y => y ∈ s))
    (h : interior s = ∅) : volume s = 0 :=
  hs.qf.volume_zero_of_interior_empty (Subring.subtype_injective _) h

/-- Change of variables for finitely many charts with dense union. -/
theorem lintegral_charts {ι : Type} [Fintype ι] {T : ι → MapBox n} {f : BoxSpace n → ℝ}
    {H : ι → BoxSpace n → ℝ} (hsa : ∀ j, SA univ (T j))
    (h1 : ∀ j, ∀ x ∈ box, T j x ∈ box)
    (h2 : ∀ j j', ∀ x ∈ box, ∀ y ∈ box, T j x = T j' y → j = j' ∧ x = y)
    (h3 : ∀ x : BoxSpace n, ∀ ε : ℝ, 0 < ε →
      ∃ y, dist y x < ε ∧ (y ∈ box → ∃ j, ∃ z ∈ box, T j z = y))
    (h4 : ∀ j, ∀ x ∈ box, ∃ M, IsDeriv (T j) x M ∧ |(Matrix.of M).det| * f (T j x) = H j x) :
    ∫⁻ y in box, ENNReal.ofReal (f y) = ∑ j, ∫⁻ x in box, ENNReal.ofReal (H j x) := by
  have hims : ∀ j, SA univ (fun y => y ∈ T j '' box) := fun j => by
    simp only [mem_image]
    have := hsa j
    have := sa_box (k := univ) (n := n)
    sadef
  have him : ∀ j, MeasurableSet (T j '' box) := fun j => measurableSet_of_sa (hims j)
  have hdisj : Pairwise (Function.onFun Disjoint fun j => T j '' box) := fun j j' hj => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact hj (h2 j j' x hx y hy e.symm).1
  have hsub : (⋃ j, T j '' box) ⊆ box := iUnion_subset fun j => by
    rintro _ ⟨x, hx, rfl⟩; exact h1 j x hx
  have hnull : volume ((box : Set (BoxSpace n)) \ ⋃ j, T j '' box) = 0 := by
    refine volume_zero_of_sa (k := univ) ?_ ?_
    · have h5 : SA univ (fun y : BoxSpace n => y ∈ (box : Set (BoxSpace n)) ∧
          ¬ ∃ j, y ∈ T j '' box) := sa_box.and (SA.exists_finite hims).not
      exact h5.congr' fun y => by
        rw [Set.mem_sdiff, mem_iUnion]
    · rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
      obtain ⟨y, hy, hy'⟩ := h3 x ε hε
      have h6 := hb hy
      obtain ⟨j, z, hz, e⟩ := hy' h6.1
      exact h6.2 (mem_iUnion.2 ⟨j, z, hz, e⟩)
  have hae : (box : Set (BoxSpace n)) =ᵐ[volume] ⋃ j, T j '' box :=
    (ae_le_set.2 hnull).antisymm (Eventually.of_forall hsub)
  rw [setLIntegral_congr hae, lintegral_iUnion him hdisj, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : ∀ x ∈ box, HasFDerivAt (T j) (fderiv ℝ (T j) x) x := fun x hx => by
    obtain ⟨M, hM, _⟩ := h4 j x hx
    exact (isDeriv_iff.1 hM).differentiableAt.hasFDerivAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurable_box
    (fun x hx => (hd x hx).hasFDerivWithinAt) (fun x hx y hy e => (h2 j j x hx y hy e).2)]
  refine setLIntegral_congr_fun measurable_box fun x hx => ?_
  obtain ⟨M, hM, hH⟩ := h4 j x hx
  rw [(isDeriv_iff.1 hM).fderiv, det_toCLM, ← ENNReal.ofReal_mul (abs_nonneg _), hH]

/-- **Fibre integrals are analytic at generic parameters.** -/
theorem fibre_integral_aux [K.Coeff] (h : Generic t₀) (hk : ∀ x ∈ K.kk, SA.Const (range t₀) x)
    (hk' : range t₀ ⊆ K.kk) {g : (Fin r → ℝ) → BoxSpace n → ℝ}
    (hg : SA ∅ (fun q : (Fin r → ℝ) × BoxSpace n => g q.1 q.2)) (hpos : ∀ t, ∀ y ∈ box, 0 ≤ g t y)
    (hfin : ∫⁻ y in box, ENNReal.ofReal (g t₀ y) ≠ ⊤) :
    ∃ F : (Fin r → ℝ) → ℝ, AnalyticAt ℝ F t₀ ∧ ∀ᶠ t in 𝓝 t₀, 0 ≤ F t ∧
      ∫⁻ y in box, ENNReal.ofReal (g t y) = ENNReal.ofReal (F t) := by
  classical
  -- rectilinearisation at `t₀`
  have ht₀ : SA.Const K.kk t₀ := SA.pi fun i => SA.of_mem (hk' (mem_range_self i))
  have hgk : SA K.kk (g t₀) := hg.of_empty.comp (f := fun y => (t₀, y))
    ((SA.const ht₀).prod_mk SA.self)
  obtain ⟨ι, _, τ, hτ, hready⟩ := K.Rect.complete n (fun _ : Unit => g t₀) fun _ => hgk
  have := Fintype.ofFinite ι
  have hdu : ∀ j, ∃ (d : Fin n → ℤ) (u : BoxSpace n → ℝ), K.Rect.Gate u ∧
      (∀ x ∈ box, |jac (τ j) x| * g t₀ (τ j x) = laur d x * u x) ∧
      (0 ≤ d ∨ ∀ x ∈ tile, u x ≠ 0) := fun j => by
    rcases (hready j).1.abs.mul ((hready j).2 ()) with h0 | ⟨d, u, hu, hu', he⟩
    · exact ⟨0, fun _ => 0, K.Rect.Gate.zero, fun x hx => by
        rw [mul_zero]; exact h0 x hx, .inl le_rfl⟩
    · exact ⟨d, u, hu, he, .inr hu'⟩
  choose d u hu he hd using hdu
  -- spread everything out
  have hT : ∀ j, ∃ T : (Fin r → ℝ) → MapBox n,
      SA ∅ (fun q : (Fin r → ℝ) × BoxSpace n => T q.1 q.2) ∧ ∀ y, T t₀ y = τ j y := fun j =>
    spread_fun ((hτ.chart j).sa.change_coeff hk)
  choose T hTsa hT0 using hT
  have hT0' : ∀ j, T j t₀ = τ j := fun j => funext (hT0 j)
  have hU : ∀ j, ∃ U : (Fin r → ℝ) → BoxSpace n → ℝ,
      SA ∅ (fun q : (Fin r → ℝ) × BoxSpace n => U q.1 q.2) ∧ EqOn (U t₀) (u j) tile := fun j => by
    obtain ⟨v, hv, hv'⟩ := gate_sa (hu j)
    obtain ⟨U, hU, hU'⟩ := spread_fun (hv.change_coeff hk)
    exact ⟨U, hU, fun y hy => (hU' y).trans (hv' hy).symm⟩
  choose U hUsa hU0 using hU
  have hbox := sa_box (k := ∅) (n := n)
  -- first-order properties of the charts
  have P1 : ∀ᶠ t in 𝓝 t₀, ∀ j, ∀ x : BoxSpace n, x ∈ (box : Set (BoxSpace n)) →
      T j t x ∈ (box : Set (BoxSpace n)) := by
    refine eventually_all.2 fun j => h _ ?_ fun x hx => ?_
    · have := hTsa j
      sadef
    · rw [hT0]; exact hτ.maps j hx
  have P2 : ∀ᶠ t in 𝓝 t₀, ∀ j j', ∀ x : BoxSpace n, x ∈ (box : Set (BoxSpace n)) →
      ∀ y : BoxSpace n, y ∈ (box : Set (BoxSpace n)) → T j t x = T j' t y → j = j' ∧ x = y := by
    refine eventually_all.2 fun j => eventually_all.2 fun j' => h _ ?_ fun x hx y hy e => ?_
    · have := hTsa j
      have := hTsa j'
      have hp : ∀ {X : Type} [SACoord X], SA ∅ (fun _ : X => j = j') := SA.prop_const
      sadef
    · rw [hT0, hT0] at e
      obtain rfl := hτ.sep j j' hx hy e
      exact ⟨rfl, (hτ.chart j).inj hx hy e⟩
  have P3 : ∀ᶠ t in 𝓝 t₀, ∀ x : BoxSpace n, ∀ ε : ℝ, 0 < ε → ∃ y : BoxSpace n, dist y x < ε ∧
      (y ∈ (box : Set (BoxSpace n)) → ∃ j, ∃ z : BoxSpace n, z ∈ (box : Set (BoxSpace n)) ∧
        T j t z = y) := by
    refine h _ ?_ fun x ε hε => ?_
    · have := hTsa
      sadef
    · by_cases hx : x ∈ (box : Set (BoxSpace n))
      · obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hτ.dense hx) ε hε
        obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 hy
        exact ⟨y, by rwa [dist_comm], fun _ => ⟨j, z, hz, by rw [hT0]; exact e⟩⟩
      · exact ⟨x, by simpa using hε, fun h' => absurd h' hx⟩
  have P4 : ∀ᶠ t in 𝓝 t₀, ∀ j, ∀ x : BoxSpace n, x ∈ (box : Set (BoxSpace n)) →
      ∃ M : Fin n → Fin n → ℝ, IsDeriv (T j t) x M ∧
        |(Matrix.of M).det| * g t (T j t x) = laur (d j) x * U j t x := by
    refine eventually_all.2 fun j => h _ ?_ fun x hx => ?_
    · have := hTsa j
      have := hUsa j
      simp only [Matrix.det_apply', Matrix.of_apply, IsDeriv, laur]
      sadef
    · obtain ⟨M, hM⟩ := exists_toCLM (fderiv ℝ (τ j) x)
      refine ⟨M, isDeriv_iff.2 ?_, ?_⟩
      · rw [hT0', hM]
        exact ((hτ.chart j).deriv hx).hasFDerivAt
      · rw [← det_toCLM, hM, hT0, hU0 j (box_tile hx)]
        exact he j x hx
  have key : ∀ᶠ t in 𝓝 t₀, ∫⁻ y in box, ENNReal.ofReal (g t y) =
      ∑ j, ∫⁻ x in box, ENNReal.ofReal (laur (d j) x * U j t x) := by
    filter_upwards [P1, P2, P3, P4] with t p1 p2 p3 p4
    refine lintegral_charts (T := fun j => T j t) (fun j => ?_) p1 p2 p3 p4
    exact (hTsa j).to_univ.comp (f := fun y => (t, y)) (SA.const_univ.prod_mk SA.self)
  -- the exponents are non-negative
  have hd0 : ∀ j, 0 ≤ d j := fun j => by
    by_contra hneg
    have hu0 := (hd j).resolve_left hneg
    have hord : K.Rect.Order (d j) (fun x => laur (d j) x * u j x) :=
      ⟨u j, hu j, hu0, fun _ _ => rfl⟩
    refine (hord.pole hneg).not_integrable ⟨?_, ?_⟩
    · exact hord.ready.smooth.continuousOn.aestronglyMeasurable measurable_box
    · have h1 : ∀ᵐ x ∂(volume.restrict (box : Set (BoxSpace n))), 0 ≤ laur (d j) x * u j x := by
        filter_upwards [ae_restrict_mem measurable_box] with x hx
        rw [← he j x hx]
        exact mul_nonneg (abs_nonneg _) (hpos _ _ (hτ.maps j hx))
      rw [hasFiniteIntegral_iff_ofReal h1]
      have h2 := key.self_of_nhds
      rw [h2] at hfin
      have h3 := (ENNReal.sum_ne_top.1 hfin) j (Finset.mem_univ j)
      rw [setLIntegral_congr_fun measurable_box (g := fun x =>
        ENNReal.ofReal (laur (d j) x * u j x)) fun x hx => by
          dsimp only; rw [hU0 j (box_tile hx)]] at h3
      exact h3.lt_top
  refine ⟨fun t => ∑ j, weightedIntegral (monomialC (hd0 j)) (slice (U j) t), ?_, ?_⟩
  · refine ContDiffAt.analyticAt (ContDiffAt.sum fun j _ => ?_)
    exact (weightedIntegral (monomialC (hd0 j))).contDiff.contDiffAt.comp t₀
      (gate_good h hk (hu j) (U j) (hUsa j) (hU0 j))
  · have hUc : ∀ᶠ t in 𝓝 t₀, ∀ j, ContinuousOn (U j t) tile :=
      eventually_all.2 fun j => h.cont_near (hUsa j) ((hu j).cont.congr (hU0 j))
    filter_upwards [key, hUc, P1, P4] with t k1 k2 k3 k4
    have h1 := fun j => lintegral_weighted (monomialC (hd0 j)) (slice (U j) t)
      (f := fun x => laur (d j) x * U j t x)
      (fun y _ => by rw [monomialC_apply, slice_apply (k2 j)])
      (fun y hy => by
        obtain ⟨M, _, hM⟩ := k4 j y hy
        rw [← hM]
        exact mul_nonneg (abs_nonneg _) (hpos _ _ (k3 j y hy)))
    refine ⟨Finset.sum_nonneg fun j _ => (h1 j).1, ?_⟩
    rw [k1, ENNReal.ofReal_sum_of_nonneg fun j _ => (h1 j).1]
    exact Finset.sum_congr rfl fun j _ => (h1 j).2

/-- **Fibre integrals are analytic at generic parameters.** -/
theorem fibre_integral (h : Generic t₀) {g : (Fin r → ℝ) → BoxSpace n → ℝ}
    (hg : SA ∅ (fun q : (Fin r → ℝ) × BoxSpace n => g q.1 q.2)) (hpos : ∀ t, ∀ y ∈ box, 0 ≤ g t y)
    (hfin : ∫⁻ y in box, ENNReal.ofReal (g t₀ y) ≠ ⊤) :
    ∃ F : (Fin r → ℝ) → ℝ, AnalyticAt ℝ F t₀ ∧ ∀ᶠ t in 𝓝 t₀, 0 ≤ F t ∧
      ∫⁻ y in box, ENNReal.ofReal (g t y) = ENNReal.ofReal (F t) := by
  let C : K.Coeff :=
    { field := paramField t₀
      closed := fun x hx => by
        refine mem_paramField_of_const ((SA.const_of_algebraic (R := paramField t₀)
          (K := ℝ) (k := range t₀) (algebraMap (paramField t₀) ℝ).injective
          (fun a => const_of_paramField a.2) hx)) }
  exact @fibre_integral_aux r n t₀ C h (fun x hx => const_of_paramField hx)
    range_subset_paramField g hg hpos hfin

end SemialgMoments.VolTame

end
