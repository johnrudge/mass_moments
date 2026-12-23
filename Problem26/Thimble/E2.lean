module

public import Problem26.Thimble.Claims
public import OAI.NumberTheory.Transcendence.Geo.SA.Points
public import OAI.NumberTheory.Transcendence.Geo.SA.Tactic

/-!
# E2: semialgebraic calculus, `SACalculus n`

* `f ∘ P` is `SA ∅` (`SA.mv_eval` + `SA.complex_alg`);
* `jac f P` is `SA ∅`: partial derivatives of `SA ∅` maps are `SA ∅` (`sa_partials'`, a copy of
  `KZ.sa_partials` from a module of the original OAI library that is not included here), and `det`
  is a polynomial in the entries;
* `sector 1 θ₁ θ₂` is `SA ∅` when `e^{iθ₁}, e^{iθ₂}` are algebraic: for `s ≠ 0`,
  `arg s = ± arccos (Re s / |s|)` (sign of `Im s`), so `θ < arg s` and `arg s < θ` are boolean
  combinations of `Im s ≥ 0` and `Re s ≷ cos θ · |s|` (any opening, no `< π` restriction).
-/

open MeasureTheory MvPolynomial Set Filter Topology
open OAI.NumberTheory.Transcendence Geo

@[expose] public section
noncomputable section

namespace Problem26.Thimble

variable {n : ℕ}

private def colMap' {m : ℕ} (y : Fin m → ℂ) : (Fin m → ℝ) →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (y i)

private lemma colMap'_apply {m : ℕ} (y : Fin m → ℂ) (x) : colMap' y x = ∑ i, x i • y i := by
  simp [colMap']

private lemma colMap'_e {m : ℕ} (y : Fin m → ℂ) (i) : colMap' y (Pi.single i 1) = y i := by
  simp [colMap'_apply, Pi.single_apply]

/-- Copy of `KZ.sa_partials` (`MumfordTate/KZ/CellReverse.lean` in the original OAI library), with
`Pi.single i 1` for `timeVector i`. -/
lemma sa_partials' {m : ℕ} {f : (Fin m → ℝ) → ℂ} (hf : SA ∅ f) :
    SA ∅ (fun x i => fderiv ℝ f x (Pi.single i 1)) := by
  let P (x : Fin m → ℝ) (y : Fin m → ℂ) := HasFDerivAt f (colMap' y) x
  have hP : SA ∅ (fun q : _ × _ => P q.1 q.2) := by
    simp only [P, hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds, colMap'_apply]
    sadef
  refine SA.of_iff (fun x y => P x y ∨ ((¬ ∃ z, P x z) ∧ y = 0)) (by sadef) ?_
  intro x y
  by_cases hd : DifferentiableAt ℝ f x
  · have hd' : P x (fun i => fderiv ℝ f x (Pi.single i 1)) := by
      unfold P
      convert hd.hasFDerivAt using 1
      ext x'
      simp only [colMap'_apply, ← map_smul, ← map_sum]
      congr
      ext i
      simp [Pi.single_apply]
    constructor
    · rintro rfl; exact .inl hd'
    · rintro (py | ⟨h, _⟩)
      · rw [HasFDerivAt.fderiv py]
        exact funext (colMap'_e y)
      exact (h ⟨_, hd'⟩).elim
  · rw [fderiv_zero_of_not_differentiableAt hd]
    have hn (z) : ¬ P x z := fun h => hd ⟨_, h⟩
    simp [hn]
    exact eq_comm

lemma sa_det {X : Type*} [SACoord X] {m : ℕ} {M : X → Fin m → Fin m → ℂ}
    (hM : SA ∅ M) : SA ∅ (fun x => Matrix.det (Matrix.of (M x))) := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  sadef

lemma sa_ev {f : MvPolynomial (Fin n) ℂ} (hf : QbarCoeffs f) : SA ∅ (fun z => ev f z) :=
  SA.mv_eval f SA.self fun d => SA.complex_alg (mem_algebraicClosure_iff.mp (hf d))

theorem sa_ev_comp {m : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : QbarCoeffs f)
    {P : (Fin m → ℝ) → (Fin n → ℂ)} (hP : SA ∅ P) : SA ∅ (fun u => ev f (P u)) :=
  (sa_ev hf).comp hP

theorem sa_jac {f : MvPolynomial (Fin n) ℂ} (hf : QbarCoeffs f)
    {P : (Fin (n + 1) → ℝ) → (Fin n → ℂ)} (hP : SA ∅ P) : SA ∅ (jac f P) := by
  have h0 : SA ∅ (fun w => (starRingEnd ℂ) (ev f (P w))) := by
    have := sa_ev_comp hf hP; sadef
  have hj : ∀ j : Fin n, SA ∅ (fun w => P w j) := fun j => (SA.app (SA.self) j).comp hP
  have hD0 := sa_partials' h0
  have hDj := fun j => sa_partials' (hj j)
  unfold jac
  refine sa_det ?_
  refine SA.pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hD0
  · simpa using hDj j

lemma re_div_mem (s : ℂ) : s.re / ‖s‖ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (Complex.abs_re_div_norm_le_one s)

lemma lt_arccos_iff' {x φ : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi) :
    φ < Real.arccos x ↔ x < Real.cos φ := by
  have hc : Real.cos φ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
  conv_lhs => rw [← Real.arccos_cos h0 hπ]
  exact Real.strictAntiOn_arccos.lt_iff_gt hc hx

lemma arccos_lt_iff' {x φ : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi) :
    Real.arccos x < φ ↔ Real.cos φ < x := by
  have hc : Real.cos φ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
  conv_lhs => rw [← Real.arccos_cos h0 hπ]
  exact Real.strictAntiOn_arccos.lt_iff_gt hx hc

lemma div_norm_lt_iff {s : ℂ} (hs : s ≠ 0) (c : ℝ) : s.re / ‖s‖ < c ↔ s.re < c * ‖s‖ :=
  div_lt_iff₀ (norm_pos_iff.mpr hs)

lemma lt_div_norm_iff {s : ℂ} (hs : s ≠ 0) (c : ℝ) : c < s.re / ‖s‖ ↔ c * ‖s‖ < s.re :=
  lt_div_iff₀ (norm_pos_iff.mpr hs)

/-- `θ < arg s` is `SA ∅` when `cos θ` is a constant. -/
lemma sa_lt_arg {θ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi)
    (hc : SA ∅ (fun _ : ℂ => Real.cos θ)) : SA ∅ (fun s : ℂ => s ≠ 0 ∧ θ < Complex.arg s) := by
  rcases lt_or_ge θ 0 with hθ | hθ
  · have h : SA ∅ (fun s : ℂ => s ≠ 0 ∧ (0 ≤ s.im ∨ Real.cos θ * ‖s‖ < s.re)) := by sadef
    refine h.congr' fun s => and_congr_right fun hs => ?_
    rcases le_or_gt 0 s.im with him | him
    · simp only [him, true_or, true_iff]
      exact hθ.trans_le (Complex.arg_nonneg_iff.mpr him)
    · simp only [not_le.mpr him, false_or]
      rw [Complex.arg_of_im_neg him, lt_neg, arccos_lt_iff' (re_div_mem s) (by linarith)
        (by linarith), Real.cos_neg, lt_div_norm_iff hs]
  · have h : SA ∅ (fun s : ℂ => s ≠ 0 ∧ (0 ≤ s.im ∧ s.re < Real.cos θ * ‖s‖)) := by sadef
    refine h.congr' fun s => and_congr_right fun hs => ?_
    rcases le_or_gt 0 s.im with him | him
    · simp only [him, true_and]
      rw [Complex.arg_of_im_nonneg_of_ne_zero him hs, lt_arccos_iff' (re_div_mem s) hθ hθ2,
        div_norm_lt_iff hs]
    · simp only [not_le.mpr him, false_and, false_iff, not_lt]
      exact (Complex.arg_neg_iff.mpr him).le.trans hθ

lemma sa_arg_lt {θ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi)
    (hc : SA ∅ (fun _ : ℂ => Real.cos θ)) : SA ∅ (fun s : ℂ => s ≠ 0 ∧ Complex.arg s < θ) := by
  rcases lt_or_ge 0 θ with hθ | hθ
  · have h : SA ∅ (fun s : ℂ => s ≠ 0 ∧ (s.im < 0 ∨ Real.cos θ * ‖s‖ < s.re)) := by sadef
    refine h.congr' fun s => and_congr_right fun hs => ?_
    rcases lt_or_ge s.im 0 with him | him
    · simp only [him, true_or, true_iff]
      exact (Complex.arg_neg_iff.mpr him).trans hθ
    · simp only [not_lt.mpr him, false_or]
      rw [Complex.arg_of_im_nonneg_of_ne_zero him hs, arccos_lt_iff' (re_div_mem s) hθ.le hθ2,
        lt_div_norm_iff hs]
  · have h : SA ∅ (fun s : ℂ => s ≠ 0 ∧ (s.im < 0 ∧ s.re < Real.cos θ * ‖s‖)) := by sadef
    refine h.congr' fun s => and_congr_right fun hs => ?_
    rcases lt_or_ge s.im 0 with him | him
    · simp only [him, true_and]
      rw [Complex.arg_of_im_neg him, neg_lt, lt_arccos_iff' (re_div_mem s) (by linarith)
        (by linarith), Real.cos_neg, div_norm_lt_iff hs]
    · simp only [not_lt.mpr him, false_and, false_iff, not_lt]
      exact hθ.trans (Complex.arg_nonneg_iff.mpr him)

lemma const_cos {θ : ℝ} (h : Complex.exp (θ * Complex.I) ∈ KZ.Qbar) :
    SA ∅ (fun _ : ℂ => Real.cos θ) := by
  have hc : SA ∅ (fun _ : ℂ => Complex.exp (θ * Complex.I)) :=
    SA.const (SA.complex_alg (mem_algebraicClosure_iff.mp h))
  have : SA ∅ (fun _ : ℂ => (Complex.exp (θ * Complex.I)).re) := by sadef
  refine this.congr fun _ => ?_
  rw [Complex.exp_ofReal_mul_I_re]

theorem sa_sector {θ₁ θ₂ : ℝ} (h1 : -Real.pi < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ ≤ Real.pi)
    (hq1 : Complex.exp (θ₁ * Complex.I) ∈ KZ.Qbar) (hq2 : Complex.exp (θ₂ * Complex.I) ∈ KZ.Qbar) :
    SA ∅ (fun s : ℂ => s ∈ sector 1 θ₁ θ₂) := by
  have hA := sa_lt_arg h1 (by linarith) (const_cos hq1)
  have hB := sa_arg_lt (by linarith) h2 (const_cos hq2)
  have hC : SA ∅ (fun s : ℂ => (s ≠ 0 ∧ θ₁ < Complex.arg s) ∧ (s ≠ 0 ∧ Complex.arg s < θ₂) ∧
      ‖s‖ < 1) := by sadef
  refine hC.congr' fun s => ?_
  simp only [sector, Set.mem_ofPred_eq, norm_pos_iff]
  tauto

theorem sACalculus : SACalculus n :=
  ⟨fun _ hf _ hP => ⟨sa_ev_comp hf hP, sa_jac hf hP⟩,
   fun _ _ h1 h12 h2 hq1 hq2 => sa_sector h1 h12 h2 hq1 hq2⟩

end Problem26.Thimble

end
