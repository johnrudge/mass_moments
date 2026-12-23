module

public import Problem26.S4.Defs
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# S4: uniform approximation on the cube by smooth functions (Stone–Weierstrass)
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Problem26.S4

variable {d : ℕ}

/-- Smooth functions as a subalgebra of `C(ℝ^d, ℝ)`. -/
def smoothSubalg (d : ℕ) : Subalgebra ℝ C(Fin d → ℝ, ℝ) where
  carrier := {g | ContDiff ℝ ∞ (g : (Fin d → ℝ) → ℝ)}
  mul_mem' := fun {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) => by
    change ContDiff ℝ ∞ (fun x => a x * b x); exact ha.mul hb
  add_mem' := fun {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) => by
    change ContDiff ℝ ∞ (fun x => a x + b x); exact ha.add hb
  algebraMap_mem' := fun r => by
    change ContDiff ℝ ∞ (fun _ => r)
    exact contDiff_const

lemma smoothSubalg_sep (d : ℕ) : (smoothSubalg d).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h; push Not at h; exact hxy (funext h)
  refine ⟨_, ⟨⟨fun u => u i, continuous_apply i⟩, ?_, rfl⟩, hi⟩
  change ContDiff ℝ ∞ (fun u : Fin d → ℝ => u i)
  exact contDiff_apply ℝ ℝ i

/-- Clamp to the cube. -/
def clamp (u : Fin d → ℝ) : Fin d → ℝ := fun i => max 0 (min 1 (u i))

lemma continuous_clamp : Continuous (clamp (d := d)) := by unfold clamp; fun_prop

lemma clamp_mem (u : Fin d → ℝ) : clamp u ∈ Cube d :=
  ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩

lemma clamp_of_mem {u : Fin d → ℝ} (hu : u ∈ Cube d) : clamp u = u := by
  funext i
  have h1 : (0 : ℝ) ≤ u i := hu.1 i
  have h2 : u i ≤ 1 := hu.2 i
  simp only [clamp]
  rw [min_eq_right h2, max_eq_right h1]

/-- Real smooth approximation on the cube. -/
theorem exists_smooth_near {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f (Cube d)) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ p ∧ ∀ u ∈ Cube d, ‖f u - p u‖ ≤ ε := by
  have hc : Continuous (f ∘ clamp) :=
    hf.comp_continuous continuous_clamp clamp_mem
  obtain ⟨g, hg, hgf⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (smoothSubalg_sep d) ⟨f ∘ clamp, hc⟩ (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)) hε
  refine ⟨g, hg, fun u hu => ?_⟩
  have := hgf u hu
  simp only [ContinuousMap.coe_mk, Function.comp_apply, clamp_of_mem hu] at this
  rw [norm_sub_rev]; exact this.le

/-- Complex smooth approximation on the cube. -/
theorem exists_smooth_near_complex {f : (Fin d → ℝ) → ℂ} (hf : ContinuousOn f (Cube d)) {ε : ℝ}
    (hε : 0 < ε) : ∃ q : (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ q ∧ ∀ u ∈ Cube d, ‖f u - q u‖ ≤ ε := by
  obtain ⟨p₁, hp₁, h₁⟩ := exists_smooth_near (Complex.continuous_re.comp_continuousOn hf)
    (half_pos hε)
  obtain ⟨p₂, hp₂, h₂⟩ := exists_smooth_near (Complex.continuous_im.comp_continuousOn hf)
    (half_pos hε)
  refine ⟨fun u => (p₁ u : ℂ) + (p₂ u : ℂ) * Complex.I, ?_, fun u hu => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp hp₁).add
      ((Complex.ofRealCLM.contDiff.comp hp₂).mul contDiff_const)
  · have e : f u - ((p₁ u : ℂ) + (p₂ u : ℂ) * Complex.I) =
        (((f u).re - p₁ u : ℝ) : ℂ) + (((f u).im - p₂ u : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    have := h₁ u hu; have := h₂ u hu
    simp only [Function.comp_apply, Real.norm_eq_abs] at *
    linarith

end Problem26.S4
