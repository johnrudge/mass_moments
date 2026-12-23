module

public import Problem26.ThmZ.World
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZJacSA
public import SemialgMoments.K.ThmZMeas

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.World`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo
open_orig OAI.NumberTheory.Transcendence.Rect

variable {N : ℕ}

lemma sa_sig : SA kk (sig (N := N)) := by
  unfold sig phi
  sadef

lemma jac_sig_sa : ∃ J : BoxSpace N → ℝ, SA kk J ∧ EqOn (jac sig) J box := by
  refine ⟨_, sa_det (f := fun x => Matrix.of fun i j => pd (fun y => sig y i) j x)
    (fun i j => by simpa using sa_pd ((SA.self.app i).comp sa_sig) j), fun x hx => ?_⟩
  rw [← jm_det]
  congr 1
  ext i j
  rw [jm_apply (sig_differentiableAt hx)]
  rfl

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
  have ht' : SA kk t' := ht.comp hs
  have hgre : SA kk gre := by
    simp only [hgre_def, box, mem_univ_pi, mem_Ioo]
    sadef
  have hgim : SA kk gim := by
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
  have hpart : ∀ (k : BoxSpace N → ℝ), SA kk k →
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
    ((hB t' gim C w₀ ht' hgim htC' hw₀ hiim).const_mul (mem_periodRing_of_mem I_mem_Qb))).congr
    fun w hw => (key w hw).symm

end SemialgMoments.K.ThmZ
