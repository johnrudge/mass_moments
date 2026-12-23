module

public import SemialgMoments.PiecesEt
public import Problem26.ThmZ.World
public import Problem26.ThmZ.Charts
public import Problem26.ThmZ.OneChart
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cylinder

/-!
# Decomposition of a semialgebraic push-forward into pieces (paper, Lemma 3.1, Proposition 3.3)

`pieceDecomp : PieceDecomp`.
-/

open MeasureTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Geo Rect Problem26 Problem26.ThmZ

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Change of variables in a cover, for vector-valued functions -/

lemma chart_integral_image' {τ : MapBox N} (h : Chart τ) (f : BoxSpace N → E) :
    ∫ x in τ '' box, f x = ∫ y in box, |jac τ y| • f (τ y) :=
  integral_image_eq_integral_abs_det_fderiv_smul volume open_box.measurableSet
    (chart_hasFDerivWithinAt h) h.inj f

lemma chart_integrableOn_image' {τ : MapBox N} (h : Chart τ) (f : BoxSpace N → E) :
    IntegrableOn f (τ '' box) ↔ IntegrableOn (fun y => |jac τ y| • f (τ y)) box :=
  integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    open_box.measurableSet (chart_hasFDerivWithinAt h) h.inj (g := f)

lemma cover_ae_eq {ι : Type} [Finite ι] {τ : ι → MapBox N} (h : Cover box τ) :
    (box : Set (BoxSpace N)) =ᵐ[volume] ⋃ k, τ k '' box := by
  have hsub : (⋃ k, τ k '' box) ⊆ box := iUnion_subset fun k => (h.maps k).image_subset
  rw [ae_eq_set]
  exact ⟨null_compl_images h, by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩

lemma cover_integrableOn_iff {ι : Type} [Finite ι] {τ : ι → MapBox N} (h : Cover box τ)
    (f : BoxSpace N → E) :
    IntegrableOn f box ↔ ∀ k, IntegrableOn (fun y => |jac (τ k) y| • f (τ k y)) box := by
  rw [integrableOn_congr_set_ae (cover_ae_eq h), integrableOn_finite_iUnion]
  exact forall_congr' fun k => chart_integrableOn_image' (h.chart k) f

lemma cover_integral {ι : Type} [Fintype ι] {τ : ι → MapBox N} (h : Cover box τ)
    {f : BoxSpace N → E} (hf : IntegrableOn f box) :
    ∫ x in box, f x = ∑ k, ∫ y in box, |jac (τ k) y| • f (τ k y) := by
  rw [setIntegral_congr_set (cover_ae_eq h), integral_iUnion_fintype
    (fun k => (h.chart k).open_image.measurableSet) h.disjoint
    (fun k => hf.mono_set ((h.maps k).image_subset))]
  exact Finset.sum_congr rfl fun k _ => chart_integral_image' (h.chart k) f

lemma box_ae_eq_cube : (box : Set (BoxSpace N)) =ᵐ[volume] Thimble.cube N :=
  Measure.univ_pi_Ioo_ae_eq_Icc (f := fun _ : Fin N => (0 : ℝ)) (g := fun _ => 1)

/-! ## One chart -/

/-- An integrable prepared function has nonnegative exponents. -/
lemma Order.nonneg_of_integrable {d : Fin N → ℤ} {h : BoxSpace N → ℝ} (ho : Order d h)
    (hi : IntegrableOn h box) : 0 ≤ d := by
  obtain ⟨u, hu, hun, he⟩ := ho
  obtain ⟨κ, hκ, hl⟩ := hu.lower hun
  intro i
  have := neg_one_lt_of_integrableOn (c := fun i => (d i : ℝ)) hκ (fun y hy => hl y (box_tile hy))
    (hi.congr_fun (fun y hy => by rw [he y hy, laur_eq_prod_rpow]; rfl) open_box.measurableSet) i
  have h2 : (-1 : ℤ) < d i := by exact_mod_cast this
  simp only [Pi.zero_apply]
  omega

lemma Ready.gate_of_integrable {h : BoxSpace N → ℝ} (hh : Ready h) (hi : IntegrableOn h box) :
    ∃ g, Gate g ∧ EqOn h g box := by
  rcases hh with h0 | ⟨d, hd⟩
  · exact ⟨_, Gate.zero, h0⟩
  · exact hd.open_gate (Order.nonneg_of_integrable hd hi)

lemma order_pow {d : Fin N → ℤ} {h : BoxSpace N → ℝ} (ho : Order d h) (m : ℕ) :
    Order (m • d) (fun x => h x ^ m) := by
  induction m with
  | zero => exact ⟨_, Gate.one, fun _ _ => one_ne_zero, by simp⟩
  | succ m ih =>
    rw [succ_nsmul]
    simp only [pow_succ]
    exact ih.mul ho

/-- If `f^m b` is integrable for all `m` and `b ≠ 0`, then `f` extends to a gate. -/
lemma gate_of_moments {f b : BoxSpace N → ℝ} (hf : Ready f) (hb : Ready b)
    (hbn : ¬ ∀ x ∈ box, b x = 0) (hi : ∀ m : ℕ, IntegrableOn (fun y => f y ^ m * b y) box) :
    ∃ g, Gate g ∧ EqOn f g box := by
  rcases hf with h0 | ⟨d, hd⟩
  · exact ⟨_, Gate.zero, h0⟩
  obtain ⟨e, he⟩ := hb.resolve_left hbn
  refine hd.open_gate fun i => ?_
  by_contra hneg
  simp only [Pi.zero_apply, not_le] at hneg
  have h1 := Order.nonneg_of_integrable ((order_pow hd ((e i).natAbs + 1)).mul he)
    (hi ((e i).natAbs + 1)) i
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at h1
  push_cast at h1
  have h2 : ((e i).natAbs : ℤ) = |e i| := Int.natCast_natAbs _
  nlinarith [le_abs_self (e i), abs_nonneg (e i)]

/-- **One chart.** -/
lemma chart_piece {f b : BoxSpace N → ℂ} (hf : Ready fun y => (f y).re)
    (hf' : Ready fun y => (f y).im) (hb : Ready fun y => (b y).re) (hb' : Ready fun y => (b y).im)
    (hfm : Measurable f) (hbm : AEStronglyMeasurable b (volume.restrict box))
    (hi : ∀ m : ℕ, IntegrableOn (fun y => f y ^ m * b y) box) :
    ∃ p : Piece, ∀ X : ℂ → ℂ, Measurable X →
      (∀ R : ℝ, ∃ C : ℝ, ∀ s, ‖s‖ ≤ R → ‖X s‖ ≤ C) →
      IntegrableOn (fun y => X (f y) * b y) box ∧ ∫ y in box, X (f y) * b y = p.int X := by
  have hi0 : IntegrableOn b box := by simpa using hi 0
  obtain ⟨b₁, gb₁, eb₁⟩ := Ready.gate_of_integrable hb hi0.re
  obtain ⟨b₂, gb₂, eb₂⟩ := Ready.gate_of_integrable hb' hi0.im
  -- the two parts of `f`, unless `b = 0`
  have hdom : ∀ (u v : ℂ → ℝ), (∀ z, |u z| ≤ ‖z‖) → (∀ z, |v z| ≤ ‖z‖) → Continuous u →
      Continuous v → ∀ m : ℕ, IntegrableOn (fun y => u (f y) ^ m * v (b y)) box := by
    intro u v hu hv cu cv m
    refine Integrable.mono (hi m) ?_ (Eventually.of_forall fun y => ?_)
    · exact (((cu.measurable.comp hfm).pow_const m).aestronglyMeasurable).mul
        (cv.comp_aestronglyMeasurable hbm)
    · rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hu _) _) (hv _) (abs_nonneg _)
        (by positivity)
  have hfg : (∀ y ∈ box, b y = 0) ∨ ∃ u₁ u₂, Gate u₁ ∧ Gate u₂ ∧
      EqOn (fun y => (f y).re) u₁ box ∧ EqOn (fun y => (f y).im) u₂ box := by
    by_cases h1 : ∀ y ∈ box, (b y).re = 0
    · by_cases h2 : ∀ y ∈ box, (b y).im = 0
      · exact .inl fun y hy => Complex.ext (h1 y hy) (h2 y hy)
      · right
        obtain ⟨u₁, g₁, e₁⟩ := gate_of_moments hf hb' h2 (hdom _ _ Complex.abs_re_le_norm
          Complex.abs_im_le_norm Complex.continuous_re Complex.continuous_im)
        obtain ⟨u₂, g₂, e₂⟩ := gate_of_moments hf' hb' h2 (hdom _ _ Complex.abs_im_le_norm
          Complex.abs_im_le_norm Complex.continuous_im Complex.continuous_im)
        exact ⟨u₁, u₂, g₁, g₂, e₁, e₂⟩
    · right
      obtain ⟨u₁, g₁, e₁⟩ := gate_of_moments hf hb h1 (hdom _ _ Complex.abs_re_le_norm
        Complex.abs_re_le_norm Complex.continuous_re Complex.continuous_re)
      obtain ⟨u₂, g₂, e₂⟩ := gate_of_moments hf' hb h1 (hdom _ _ Complex.abs_im_le_norm
        Complex.abs_re_le_norm Complex.continuous_im Complex.continuous_re)
      exact ⟨u₁, u₂, g₁, g₂, e₁, e₂⟩
  obtain ⟨u₁, u₂, gu₁, gu₂, hu⟩ : ∃ u₁ u₂, Gate u₁ ∧ Gate u₂ ∧
      ∀ y ∈ box, b y = 0 ∨ f y = (u₁ y : ℂ) + Complex.I * u₂ y := by
    rcases hfg with h | ⟨u₁, u₂, g₁, g₂, e₁, e₂⟩
    · exact ⟨_, _, Gate.zero, Gate.zero, fun y hy => .inl (h y hy)⟩
    · refine ⟨u₁, u₂, g₁, g₂, fun y hy => .inr ?_⟩
      rw [← e₁ hy, ← e₂ hy]
      apply Complex.ext <;> simp
  obtain ⟨p, hp⟩ := PiecesEt.exists_piece ![u₁, u₂, b₁, b₂] (by
    intro i; fin_cases i <;> assumption)
  refine ⟨p, fun X hX hXb => ?_⟩
  have he : EqOn (fun y => X (f y) * b y)
      (fun y => X ((u₁ y : ℂ) + Complex.I * u₂ y) * ((b₁ y : ℂ) + Complex.I * b₂ y)) box := by
    intro y hy
    have h1 : b y = (b₁ y : ℂ) + Complex.I * b₂ y := by
      rw [← eb₁ hy, ← eb₂ hy]
      apply Complex.ext <;> simp
    rcases hu y hy with h | h
    · simp only [h, ← h1, mul_zero]
    · simp only [h, ← h1]
  constructor
  · have hc : ContinuousOn (fun y => (u₁ y : ℂ) + Complex.I * u₂ y) tile :=
      (Complex.continuous_ofReal.comp_continuousOn gu₁.cont).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn gu₂.cont))
    obtain ⟨R, hR⟩ := compact_tile.exists_bound_of_continuousOn hc
    obtain ⟨C, hC⟩ := hXb R
    refine Integrable.mono' (hi0.norm.const_mul C)
      ((hX.comp hfm).aestronglyMeasurable.mul hbm) ?_
    filter_upwards [ae_restrict_mem open_box.measurableSet] with y hy
    rw [norm_mul]
    rcases hu y hy with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_right
        (hC _ (by rw [h]; exact hR y (box_tile hy))) (norm_nonneg _)
  · rw [hp X, setIntegral_congr_fun open_box.measurableSet he,
      setIntegral_congr_set box_ae_eq_cube]
    rfl

/-! ## Assembly -/

/-- **The decomposition into pieces.** -/
theorem pieceDecomp : PieceDecomp := by
  intro N f g hf hg hint
  obtain ⟨J, hJ, hJe⟩ := jac_sig_sa (N := N)
  have hs := sa_sig (N := N)
  let f' : BoxSpace N → ℂ := fun y => f (sig y)
  let g' : BoxSpace N → ℂ := fun y => ((|J y| : ℝ) : ℂ) * g (sig y)
  have hf' : SA ∅ f' := hf.comp hs
  have hg' : SA ∅ g' := by have := hg.comp hs; simp only [g']; sadef
  obtain ⟨ι, _, τ, hcov, hτ⟩ := Rect.complete N
    (fun i : Fin 4 => ![fun y => (f' y).re, fun y => (f' y).im, fun y => (g' y).re,
      fun y => (g' y).im] i) (by
        intro i; fin_cases i <;> simp <;> sadef)
  have := Fintype.ofFinite ι
  have hR : ∀ k, (Ready fun y => (f' (τ k y)).re) ∧ (Ready fun y => (f' (τ k y)).im) ∧
      (Ready fun y => (g' (τ k y)).re) ∧ (Ready fun y => (g' (τ k y)).im) := fun k =>
    ⟨(hτ k).2 0, (hτ k).2 1, (hτ k).2 2, (hτ k).2 3⟩
  have hfm := sa_measurable_complex hf'
  have hgm := sa_measurable_complex hg'
  -- transport to the box
  have hbox : ∀ X : ℂ → ℂ, EqOn (fun y => |jac sig y| • (X (f (sig y)) * g (sig y)))
      (fun y => X (f' y) * g' y) box := by
    intro X y hy
    simp only [f', g', hJe hy, Complex.real_smul]
    ring
  have hsa : ∀ k, Measurable (τ k) := fun k => sa_measurable_vec (hcov.chart k).sa
  have hch : ∀ (X : ℂ → ℂ) k, (fun y => |jac (τ k) y| • (X (f' (τ k y)) * g' (τ k y))) =
      fun y => X (f' (τ k y)) * (((|jac (τ k) y| : ℝ) : ℂ) * g' (τ k y)) := by
    intro X k; funext y; rw [Complex.real_smul]; ring
  have hm : ∀ m : ℕ, IntegrableOn (fun y => f' y ^ m * g' y) box := fun m =>
    ((integrable_sig_iff _).mp (hint m)).congr_fun (hbox (· ^ m)) open_box.measurableSet
  have key : ∀ k, ∃ p : Piece, ∀ X : ℂ → ℂ, Measurable X →
      (∀ R : ℝ, ∃ C : ℝ, ∀ s, ‖s‖ ≤ R → ‖X s‖ ≤ C) →
      IntegrableOn (fun y => X (f' (τ k y)) * (((|jac (τ k) y| : ℝ) : ℂ) * g' (τ k y))) box ∧
      ∫ y in box, X (f' (τ k y)) * (((|jac (τ k) y| : ℝ) : ℂ) * g' (τ k y)) = p.int X := by
    intro k
    obtain ⟨h1, h2, h3, h4⟩ := hR k
    refine chart_piece h1 h2 ?_ ?_ (hfm.comp (hsa k)) ?_ fun m => ?_
    · exact ((hτ k).1.abs.mul h3).congr fun y _ => by simp
    · exact ((hτ k).1.abs.mul h4).congr fun y _ => by simp
    · obtain ⟨K, hK, hKe⟩ := jac_sa_on_box (hcov.chart k)
      have : Measurable fun y => ((|K y| : ℝ) : ℂ) * g' (τ k y) :=
        (Complex.measurable_ofReal.comp (continuous_abs.measurable.comp (sa_measurable hK))).mul (hgm.comp (hsa k))
      refine this.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem open_box.measurableSet] with y hy
      rw [hKe hy]
    · have := (cover_integrableOn_iff hcov _).mp (hm m) k
      rwa [hch (· ^ m) k] at this
  choose p hp using key
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => p (e.symm i), fun X hX hXb => ?_⟩
  have hI : IntegrableOn (fun y => X (f' y) * g' y) box := by
    rw [cover_integrableOn_iff hcov]
    intro k
    rw [hch X k]
    exact (hp k X hX hXb).1
  constructor
  · rw [integrable_sig_iff]
    exact hI.congr_fun (hbox X).symm open_box.measurableSet
  · rw [integral_sig, setIntegral_congr_fun open_box.measurableSet (hbox X),
      cover_integral hcov hI, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hch X]
    exact (hp _ X hX hXb).2

end SemialgMoments

end
