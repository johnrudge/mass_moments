module

public import Problem26.ThmZ.JacSA
public import Problem26.ThmZ.Meas
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# From `ℝ^N` (complex `g`, no support condition) to the real cube case

`zRep_of_boxRep : BoxRep N → ZRep N`. The SA diffeomorphism `σ : box → ℝ^N`,
`σ(y)ᵢ = φ(2yᵢ - 1)`, `φ(s) = s/√(1-s²)` (inverse `x ↦ (1 + x/√(1+x²))/2`) transports the
integral to the cube with density `|jac σ|`; then split `g` into real and imaginary parts.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo

/-- `φ(s) = s/√(1-s²)`. -/
def phi (s : ℝ) : ℝ := s / √(1 - s ^ 2)

lemma phi_inv (x : ℝ) : |x / √(1 + x ^ 2)| < 1 ∧ phi (x / √(1 + x ^ 2)) = x := by
  have hr : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · rw [abs_div, abs_of_pos hr, div_lt_one hr]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  · unfold phi
    have h1 : 1 - (x / √(1 + x ^ 2)) ^ 2 = (1 / √(1 + x ^ 2)) ^ 2 := by
      field_simp; rw [hr2]; ring
    rw [h1, Real.sqrt_sq (by positivity)]
    field_simp

lemma inv_phi {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : phi s / √(1 + phi s ^ 2) = s := by
  have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hq : 0 < √(1 - s ^ 2) := Real.sqrt_pos.mpr h0
  have hq2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h0.le
  unfold phi
  have h1 : 1 + (s / √(1 - s ^ 2)) ^ 2 = (1 / √(1 - s ^ 2)) ^ 2 := by
    field_simp; rw [hq2]; ring
  rw [h1, Real.sqrt_sq (by positivity)]
  field_simp

variable {N : ℕ}

/-- The SA diffeomorphism `box → ℝ^N`. -/
def sig (y : Fin N → ℝ) : Fin N → ℝ := fun i => phi (2 * y i - 1)

lemma sa_sig : SA ∅ (sig (N := N)) := by
  unfold sig phi
  sadef

lemma two_mul_sub_mem {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : 2 * y - 1 ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma sig_injOn : InjOn (sig (N := N)) box := by
  intro y hy y' hy' h
  funext i
  have e := congrFun h i
  simp only [sig] at e
  have h1 := inv_phi (two_mul_sub_mem (mem_box.mp hy i))
  have h2 := inv_phi (two_mul_sub_mem (mem_box.mp hy' i))
  rw [e] at h1
  linarith

lemma sig_image : sig '' (box : Set (BoxSpace N)) = univ := by
  refine eq_univ_of_forall fun x => ?_
  refine ⟨fun i => (1 + x i / √(1 + x i ^ 2)) / 2, ?_, ?_⟩
  · rw [mem_box]
    intro i
    have := (phi_inv (x i)).1
    rw [abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  · funext i
    simp only [sig]
    have : 2 * ((1 + x i / √(1 + x i ^ 2)) / 2) - 1 = x i / √(1 + x i ^ 2) := by ring
    rw [this, (phi_inv (x i)).2]

lemma phi_differentiableAt {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ phi s := by
  have h0 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have hq : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (by nlinarith [hs.1, hs.2])
    (Ne.symm h0))).ne'
  unfold phi
  exact differentiableAt_id.div ((differentiableAt_const _).sub
    (differentiableAt_id.pow 2) |>.sqrt h0) hq

lemma sig_differentiableAt {y : BoxSpace N} (hy : y ∈ box) : DifferentiableAt ℝ sig y := by
  rw [differentiableAt_pi]
  intro i
  have h := phi_differentiableAt (two_mul_sub_mem (mem_box.mp hy i))
  have h2 : DifferentiableAt ℝ (fun y : BoxSpace N => 2 * y i - 1) y := by fun_prop
  exact h.comp y h2

lemma sig_hasFDerivWithinAt :
    ∀ y ∈ (box : Set (BoxSpace N)), HasFDerivWithinAt sig (fderiv ℝ sig y) box y :=
  fun _ hy => (sig_differentiableAt hy).hasFDerivAt.hasFDerivWithinAt

lemma jac_sig_sa : ∃ J : BoxSpace N → ℝ, SA ∅ J ∧ EqOn (jac sig) J box := by
  refine ⟨_, sa_det (f := fun x => Matrix.of fun i j => pd (fun y => sig y i) j x)
    (fun i j => by simpa using sa_pd ((SA.self.app i).comp sa_sig) j), fun x hx => ?_⟩
  rw [← jm_det]
  congr 1
  ext i j
  rw [jm_apply (sig_differentiableAt hx)]
  rfl

lemma integral_sig {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : BoxSpace N → E) :
    ∫ x, h x = ∫ y in box, |jac sig y| • h (sig y) := by
  have := integral_image_eq_integral_abs_det_fderiv_smul volume open_box.measurableSet
    sig_hasFDerivWithinAt sig_injOn h
  rw [sig_image, Measure.restrict_univ] at this
  exact this

lemma integrable_sig_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : BoxSpace N → E) :
    Integrable h ↔ IntegrableOn (fun y => |jac sig y| • h (sig y)) box := by
  have := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume open_box.measurableSet
    sig_hasFDerivWithinAt sig_injOn (g := h)
  rw [sig_image, integrableOn_univ] at this
  exact this

theorem zRep_of_boxRep (hB : BoxRep N) : ZRep N := by
  classical
  intro t g C w₀ ht hg htC hw₀ hint
  obtain ⟨J, hJ, hJe⟩ := jac_sig_sa (N := N)
  have hs := sa_sig (N := N)
  set t' : BoxSpace N → ℝ := fun y => t (sig y) with ht'_def
  set gre : BoxSpace N → ℝ := fun y => if y ∈ box then |J y| * (g (sig y)).re else 0
    with hgre_def
  set gim : BoxSpace N → ℝ := fun y => if y ∈ box then |J y| * (g (sig y)).im else 0
    with hgim_def
  have ht' : SA ∅ t' := ht.comp hs
  have hgre : SA ∅ gre := by
    simp only [hgre_def, box, mem_univ_pi, mem_Ioo]
    sadef
  have hgim : SA ∅ gim := by
    simp only [hgim_def, box, mem_univ_pi, mem_Ioo]
    sadef
  have htC' : ∀ y ∈ (box : Set (BoxSpace N)), 0 ≤ t' y ∧ t' y ≤ C := fun y _ => htC _
  have hmt := sa_measurable ht
  have hmg := sa_measurable_complex hg
  -- the complex integrand on the cube is integrable for `w ≥ w₀`
  have hintC : ∀ w, w₀ ≤ w → IntegrableOn
      (fun y => |jac sig y| • (((t' y ^ w : ℝ) : ℂ) * g (sig y))) box := by
    intro w hw
    exact (integrable_sig_iff _).mp
      (integrable_rpow_mono_complex hmt hmg.aestronglyMeasurable htC hw₀ hw hint)
  have hre : ∀ w : ℝ, ∀ y ∈ (box : Set (BoxSpace N)),
      (|jac sig y| • (((t' y ^ w : ℝ) : ℂ) * g (sig y))).re = t' y ^ w * gre y := by
    intro w y hy
    simp [hgre_def, hy, hJe hy, Complex.mul_re]
    ring
  have him : ∀ w : ℝ, ∀ y ∈ (box : Set (BoxSpace N)),
      (|jac sig y| • (((t' y ^ w : ℝ) : ℂ) * g (sig y))).im = t' y ^ w * gim y := by
    intro w y hy
    simp [hgim_def, hy, hJe hy, Complex.mul_im]
    ring
  have key : ∀ w, w₀ ≤ w → ∫ u, ((t u ^ w : ℝ) : ℂ) * g u =
      ((∫ y in box, t' y ^ w * gre y : ℝ) : ℂ) +
        Complex.I * ((∫ y in box, t' y ^ w * gim y : ℝ) : ℂ) := by
    intro w hw
    rw [integral_sig]
    apply Complex.ext
    · have h := integral_re (hintC w hw)
      simp only [RCLike.re_to_complex] at h
      rw [← h, setIntegral_congr_fun open_box.measurableSet (hre w)]
      simp
    · have h := integral_im (hintC w hw)
      simp only [RCLike.im_to_complex] at h
      rw [← h, setIntegral_congr_fun open_box.measurableSet (him w)]
      simp
  -- integrability at `w₀` of the real parts
  have hbase : IntegrableOn (fun y => |jac sig y| * (t' y ^ w₀ * ‖g (sig y)‖)) box := by
    simpa [smul_eq_mul] using (integrable_sig_iff (fun u => t u ^ w₀ * ‖g u‖)).mp hint
  have hmt' : Measurable t' := sa_measurable ht'
  have hpart : ∀ (k : BoxSpace N → ℝ), SA ∅ k →
      (∀ y ∈ (box : Set (BoxSpace N)), |k y| ≤ |jac sig y| * ‖g (sig y)‖) →
      IntegrableOn (fun y => t' y ^ w₀ * k y) box := by
    intro k hk hkb
    refine Integrable.mono' hbase
      ((hmt'.pow_const w₀).mul (sa_measurable hk)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem open_box.measurableSet] with y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (htC _).1 _)]
    have h0 : 0 ≤ t' y ^ w₀ := Real.rpow_nonneg (htC _).1 _
    calc t' y ^ w₀ * |k y| ≤ t' y ^ w₀ * (|jac sig y| * ‖g (sig y)‖) :=
          mul_le_mul_of_nonneg_left (hkb y hy) h0
      _ = |jac sig y| * (t' y ^ w₀ * ‖g (sig y)‖) := by ring
  have hire : IntegrableOn (fun y => t' y ^ w₀ * gre y) box := hpart gre hgre fun y hy => by
    simp only [hgre_def, hy, if_true, abs_mul, abs_abs, ← hJe hy]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have hiim : IntegrableOn (fun y => t' y ^ w₀ * gim y) box := hpart gim hgim fun y hy => by
    simp only [hgim_def, hy, if_true, abs_mul, abs_abs, ← hJe hy]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)
  exact ((hB t' gre C w₀ ht' hgre htC' hw₀ hire).add
    ((hB t' gim C w₀ ht' hgim htC' hw₀ hiim).const_mul KZ.mem_complex_I)).congr
    fun w hw => (key w hw).symm

end Problem26.ThmZ
