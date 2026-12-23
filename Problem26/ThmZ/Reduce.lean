module

public import Problem26.ThmZ.IBP
public import Problem26.ThmZ.RepMore
public import Problem26.ThmZ.LogStmt

/-!
# Reduction of one chart to tame integrals (paper, Lemma 7.3 and Proposition 7.6)

Induction on `D = Σ_j max(0, -b_j)` at fixed dimension, using the boundary-free integration by
parts `ibp_box` in a coordinate `j` with `b_j < 0`:
`(w a_j + b_j + 1) I(b, v) = (w a_j + b_j + 2) I(b', v) - I(b', v₂) - w I(b', v₃)`,
`b' = b + e_j`, `v₂ = (1 - y_j) ∂_j v`, `v₃ = (1 - y_j) (∂_j u / u) v` (all in `SmoothSA`).
The base case `D = 0` is `TameClaim`.
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Rect Geo Polynomial
open scoped ContDiff

variable {N : ℕ}

/-- The chart integral as a complex number. -/
def Jint (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) (w : ℝ) : ℂ :=
  ((∫ y in box, mono (cexp a b w) y * Kf u v w y : ℝ) : ℂ)

section Step

variable {u v : BoxSpace N → ℝ} (hu : SmoothSA u) (hv : SmoothSA v) (hpos : ∀ y ∈ tile, 0 < u y)
include hu hv hpos

lemma Kf_contDiffOn (w : ℝ) : ContDiffOn ℝ 1 (Kf u v w) tile :=
  ((hu.contDiffOn (by simp)).rpow_const_of_ne fun y hy => (hpos y hy).ne').mul
    (hv.contDiffOn (by simp))

omit hv in
lemma Kf_continuousOn' {v : BoxSpace N → ℝ} (hv : ContinuousOn v tile) (w : ℝ) :
    ContinuousOn (Kf u v w) tile :=
  (hu.continuousOn.rpow_const fun y hy => .inl (hpos y hy).ne').mul hv

lemma dpart_Kf (w : ℝ) (j : Fin N) {y : BoxSpace N} (hy : y ∈ box) :
    dpart (Kf u v w) j y =
      u y ^ w * (w * (dpart u j y * ((u y)⁻¹ * v y)) + dpart v j y) := by
  have hU := hasDerivAt_line (Kf_contDiffOn hu hv hpos w) hy j
  have hu' := hasDerivAt_line (hu.contDiffOn (n := 1) (by simp)) hy j
  have hv' := hasDerivAt_line (hv.contDiffOn (n := 1) (by simp)) hy j
  have huy : u y ≠ 0 := (hpos y (box_tile hy)).ne'
  have h := (hu'.rpow_const (p := w) (.inl (by rwa [Function.update_eq_self]))).mul hv'
  have := hU.unique h
  simp only [Function.update_eq_self] at this
  rw [this, Real.rpow_sub_one huy]
  field_simp

end Step

lemma cexp_add_single (a b : Fin N → ℤ) (j : Fin N) (w : ℝ) :
    cexp a (b + Pi.single j 1) w = cexp a b w + Pi.single j (1:ℝ) := by
  funext i
  by_cases h : i = j
  · subst h; simp [cexp]; ring
  · simp [cexp, Pi.single_apply, h]

/-- One integration-by-parts step, for a fixed `w` (paper, Lemma 7.3). -/
lemma ibp_step {a b : Fin N → ℤ} {u v : BoxSpace N → ℝ} (hu : SmoothSA u) (hv : SmoothSA v)
    (hpos : ∀ y ∈ tile, 0 < u y) (j : Fin N) {w : ℝ} (hc : ∀ i, -1 < cexp a b w i) :
    ((w * a j + b j + 1 : ℝ) : ℂ) * Jint a b u v w =
      ((w * a j + b j + 2 : ℝ) : ℂ) * Jint a (b + Pi.single j 1) u v w
        - Jint a (b + Pi.single j 1) u (fun y => (1 - y j) * dpart v j y) w
        - (w : ℂ) * Jint a (b + Pi.single j 1) u
            (fun y => (1 - y j) * (dpart u j y * ((u y)⁻¹ * v y))) w := by
  have hibp := ibp_box hc (Kf_contDiffOn hu hv hpos w) j
  rw [← cexp_add_single] at hibp
  set c' := cexp a (b + Pi.single j 1) w
  have hc' : ∀ i, -1 < c' i := by
    intro i
    simp only [c', cexp_add_single, Pi.add_apply]
    have := hc i
    by_cases h : i = j
    · subst h; simp; linarith
    · simp [Pi.single_apply, h, this]
  have hv₂ : SmoothSA (fun y => (1 - y j) * dpart v j y) := (SmoothSA.one_sub_coord j).mul (hv.dpart j)
  have hv₃ : SmoothSA (fun y => (1 - y j) * (dpart u j y * ((u y)⁻¹ * v y))) :=
    (SmoothSA.one_sub_coord j).mul ((hu.dpart j).mul ((hu.inv hpos).mul hv))
  have i1 := integrableOn_mono_mul hc' (Kf_continuousOn' hu hpos hv.continuousOn w)
  have i2 := integrableOn_mono_mul hc' (Kf_continuousOn' hu hpos hv₂.continuousOn w)
  have i3 := integrableOn_mono_mul hc' (Kf_continuousOn' hu hpos hv₃.continuousOn w)
  have hrhs : ∫ y in box, mono c' y * ((cexp a b w j + 2) * Kf u v w y -
      (1 - y j) * dpart (Kf u v w) j y) =
      (w * a j + b j + 2) * (∫ y in box, mono c' y * Kf u v w y)
        - (∫ y in box, mono c' y * Kf u (fun y => (1 - y j) * dpart v j y) w y)
        - w * ∫ y in box, mono c' y *
            Kf u (fun y => (1 - y j) * (dpart u j y * ((u y)⁻¹ * v y))) w y := by
    have hcongr : ∫ y in box, mono c' y * ((cexp a b w j + 2) * Kf u v w y -
        (1 - y j) * dpart (Kf u v w) j y) =
        ∫ y in box, (((w * a j + b j + 2) * (mono c' y * Kf u v w y)
          - mono c' y * Kf u (fun y => (1 - y j) * dpart v j y) w y)
          - w * (mono c' y * Kf u (fun y => (1 - y j) * (dpart u j y * ((u y)⁻¹ * v y))) w y)) := by
      refine setIntegral_congr_fun open_box.measurableSet fun y hy => ?_
      rw [dpart_Kf hu hv hpos w j hy]
      simp only [Kf, cexp]
      ring
    rw [hcongr, integral_sub, integral_sub, integral_const_mul, integral_const_mul] <;>
      first | exact i2 | exact i1.const_mul _ | exact i3.const_mul _ | exact (i1.const_mul _).sub i2
  rw [hrhs] at hibp
  simp only [Jint]
  have hcj : cexp a b w j + 1 = w * a j + b j + 1 := by simp [cexp]
  rw [hcj] at hibp
  rw [← Complex.ofReal_mul, hibp]
  push_cast
  ring

/-- `D = Σ_j max(0, -b_j)`. -/
def defect (b : Fin N → ℤ) : ℕ := ∑ j, (-b j).toNat

lemma defect_step {b : Fin N → ℤ} {j : Fin N} (hj : b j < 0) :
    defect (b + Pi.single j 1) + 1 = defect b := by
  classical
  unfold defect
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ x ∈ Finset.univ.erase j, (-(b + Pi.single j 1 : Fin N → ℤ) x).toNat =
      ∑ x ∈ Finset.univ.erase j, (-b x).toNat := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [Pi.single_apply, Finset.ne_of_mem_erase hx]
  rw [hrest]
  simp only [Pi.add_apply, Pi.single_eq_same]
  omega

lemma defect_zero {b : Fin N → ℤ} (h : defect b = 0) : 0 ≤ b := by
  intro i
  have : (-b i).toNat = 0 :=
    (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  simp only [Pi.zero_apply]
  omega

/-- **Reduction**: every chart integral with exponents `> -1` on `[w₀, ∞)` has a period
representation, given the tame case. -/
theorem jint_rep (hT : TameClaim N) :
    ∀ (D : ℕ) (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) (w₀ : ℝ), defect b = D → 0 ≤ a →
      SmoothSA u → SmoothSA v → (∀ y ∈ tile, 0 < u y) → 0 < w₀ →
      (∀ i, -1 < w₀ * a i + b i) → PeriodRep w₀ (Jint a b u v) := by
  intro D
  induction D with
  | zero =>
    intro a b u v w₀ hD ha hu hv hpos hw₀ _
    exact hT a b u v w₀ ha (defect_zero hD) hu.continuousOn hv.continuousOn hpos hu.2 hv.2 hw₀
  | succ D ih =>
    intro a b u v w₀ hD ha hu hv hpos hw₀ hexp
    obtain ⟨j, hj⟩ : ∃ j, b j < 0 := by
      by_contra h
      push Not at h
      have : defect b = 0 := Finset.sum_eq_zero fun i _ => by simp; exact h i
      omega
    have hD' : defect (b + Pi.single j 1) = D := by have := defect_step hj; omega
    have haj : (1 : ℝ) ≤ a j := by
      have h1 := hexp j
      have h2 : (b j : ℝ) ≤ -1 := by exact_mod_cast (show b j ≤ -1 by omega)
      have h3 : (0 : ℝ) < a j := by
        by_contra h
        push Not at h
        nlinarith
      exact_mod_cast (show (1 : ℤ) ≤ a j by exact_mod_cast (show (0:ℝ) < a j from h3))
    have hexp' : ∀ i, -1 < w₀ * a i + ((b + Pi.single j 1 : Fin N → ℤ) i : ℝ) := by
      intro i
      have := hexp i
      by_cases h : i = j
      · subst h; simp; linarith
      · simp [Pi.single_apply, h, this]
    have hv₂ : SmoothSA (fun y => (1 - y j) * dpart v j y) :=
      (SmoothSA.one_sub_coord j).mul (hv.dpart j)
    have hv₃ : SmoothSA (fun y => (1 - y j) * (dpart u j y * ((u y)⁻¹ * v y))) :=
      (SmoothSA.one_sub_coord j).mul ((hu.dpart j).mul ((hu.inv hpos).mul hv))
    have R1 := ih a _ u v w₀ hD' ha hu hv hpos hw₀ hexp'
    have R2 := ih a _ u _ w₀ hD' ha hu hv₂ hpos hw₀ hexp'
    have R3 := ih a _ u _ w₀ hD' ha hu hv₃ hpos hw₀ hexp'
    -- polynomials `P₁ = a_j X + b_j + 1`, `P₂ = a_j X + b_j + 2`
    set P₁ : ℚ[X] := Polynomial.C (a j : ℚ) * X + Polynomial.C ((b j : ℚ) + 1)
    set P₂ : ℚ[X] := Polynomial.C (a j : ℚ) * X + Polynomial.C ((b j : ℚ) + 2)
    have eP₁ : ∀ w : ℝ, (P₁.map (algebraMap ℚ ℂ)).eval (w : ℂ) = ((w * a j + b j + 1 : ℝ) : ℂ) := by
      intro w; simp [P₁]; ring
    have eP₂ : ∀ w : ℝ, (P₂.map (algebraMap ℚ ℂ)).eval (w : ℂ) = ((w * a j + b j + 2 : ℝ) : ℂ) := by
      intro w; simp [P₂]; ring
    have hpos₁ : ∀ w, w₀ ≤ w → 0 < w * a j + b j + 1 := by
      intro w hw
      have := hexp j
      nlinarith
    have hR := (((R1.mul_ratpoly P₂).sub R2).sub R3.mul_X).div_ratpoly P₁
      (fun w hw => by rw [eP₁]; exact_mod_cast (hpos₁ w hw).ne')
    refine hR.congr fun w hw => ?_
    have hc : ∀ i, -1 < cexp a b w i := by
      intro i
      have h1 := hexp i
      have h2 : (0:ℝ) ≤ a i := by exact_mod_cast ha i
      simp only [cexp]
      nlinarith
    have hstep := ibp_step (a := a) (b := b) hu hv hpos j hc
    have hne : ((w * a j + b j + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos₁ w hw).ne'
    rw [eP₁, eP₂, div_eq_iff hne, mul_comm (Jint a b u v w), hstep]

end Problem26.ThmZ
