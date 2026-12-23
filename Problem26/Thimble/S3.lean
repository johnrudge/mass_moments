module

public import Problem26.Thimble.Claims
public import Problem26.Thimble.S3Core

/-!
# Block S3: the contraction `S3Contract n` (paper, Proposition 10.1)

Construction (see also `S3Contract` in `Claims.lean`):
* `Phi f z = (z/√(1+|z|²), f̃(f z))`, `f̃(w) = w/√(1+|w|²)`; `Gr f = closure (range (Phi f))` is a
  compact `SA ∅` subset of `ℂ^n × ℂ` and `range (Phi f) = Gr f ∩ {|y| < 1}` (`Gr_eq`).
* `contraction_core` (S3Core.lean, OAI triangulation + cut homotopy) on `X = Gr f` with
  `F = f̃` and the family: finite part, the flats `{z_j = 0}`, `{z_j = 1}`, and `f̃⁻¹(V)`.
* `G(s,z) = Pinv(H(s·β(z), Phi z))` for `s < 1` (`H` extended by the identity off `U`), with the
  cut-off `β = clamp(2 - |f̃(f z)|/δ₁)`.
-/

@[expose] public section
noncomputable section

namespace Problem26.Thimble.S3

open Set Topology Filter OAI.NumberTheory.Transcendence Geo MvPolynomial
open scoped unitInterval

variable {n : ℕ}

/-! ## The open cone is `SA ∅` -/

lemma cos_lt_cos_iff_neg {a b : ℝ} (ha : -Real.pi ≤ a) (ha0 : a ≤ 0) (hb : -Real.pi ≤ b)
    (hb0 : b ≤ 0) : Real.cos a < Real.cos b ↔ a < b := by
  rw [← Real.cos_neg a, ← Real.cos_neg b,
    Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

lemma cos_le_cos_iff_neg {a b : ℝ} (ha : -Real.pi ≤ a) (ha0 : a ≤ 0) (hb : -Real.pi ≤ b)
    (hb0 : b ≤ 0) : Real.cos a ≤ Real.cos b ↔ a ≤ b := by
  rw [← Real.cos_neg a, ← Real.cos_neg b,
    Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

lemma re_eq_norm_mul_cos {w : ℂ} (hw : w ≠ 0) : w.re = ‖w‖ * Real.cos (Complex.arg w) := by
  rw [Complex.cos_arg hw]; field_simp [norm_ne_zero_iff.mpr hw]

lemma arg_lt_iff_pos {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ Real.pi) {w : ℂ} (hw : w ≠ 0) :
    Complex.arg w < γ ↔ w.im < 0 ∨ (0 ≤ w.im ∧ ‖w‖ * Real.cos γ < w.re) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  by_cases him : w.im < 0
  · simp only [him, true_or, iff_true]
    exact (Complex.arg_neg_iff.mpr him).trans_le hγ0
  · push Not at him
    simp only [not_lt.mpr him, false_or, him, true_and]
    have ha0 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr him
    rw [re_eq_norm_mul_cos hw, mul_lt_mul_iff_right₀ hn,
      Real.strictAntiOn_cos.lt_iff_gt ⟨hγ0, hγ⟩ ⟨ha0, Complex.arg_le_pi w⟩]

lemma arg_le_iff_pos {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ Real.pi) {w : ℂ} (hw : w ≠ 0) :
    Complex.arg w ≤ γ ↔ w.im < 0 ∨ (0 ≤ w.im ∧ ‖w‖ * Real.cos γ ≤ w.re) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  by_cases him : w.im < 0
  · simp only [him, true_or, iff_true]
    exact (Complex.arg_neg_iff.mpr him).le.trans hγ0
  · push Not at him
    simp only [not_lt.mpr him, false_or, him, true_and]
    have ha0 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr him
    rw [re_eq_norm_mul_cos hw, mul_le_mul_iff_right₀ hn,
      Real.strictAntiOn_cos.le_iff_ge ⟨hγ0, hγ⟩ ⟨ha0, Complex.arg_le_pi w⟩]

lemma arg_lt_iff_neg {γ : ℝ} (hγ0 : γ < 0) (hγ : -Real.pi < γ) {w : ℂ} (hw : w ≠ 0) :
    Complex.arg w < γ ↔ w.im < 0 ∧ w.re < ‖w‖ * Real.cos γ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  by_cases him : w.im < 0
  · simp only [him, true_and]
    have ha0 : Complex.arg w < 0 := Complex.arg_neg_iff.mpr him
    rw [re_eq_norm_mul_cos hw, mul_lt_mul_iff_right₀ hn,
      cos_lt_cos_iff_neg (Complex.neg_pi_lt_arg w).le ha0.le hγ.le hγ0.le]
  · simp only [him, false_and, iff_false, not_lt]
    exact hγ0.le.trans (Complex.arg_nonneg_iff.mpr (not_lt.mp him))

lemma arg_le_iff_neg {γ : ℝ} (hγ0 : γ < 0) (hγ : -Real.pi < γ) {w : ℂ} (hw : w ≠ 0) :
    Complex.arg w ≤ γ ↔ w.im < 0 ∧ w.re ≤ ‖w‖ * Real.cos γ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  by_cases him : w.im < 0
  · simp only [him, true_and]
    have ha0 : Complex.arg w < 0 := Complex.arg_neg_iff.mpr him
    rw [re_eq_norm_mul_cos hw, mul_le_mul_iff_right₀ hn,
      cos_le_cos_iff_neg (Complex.neg_pi_lt_arg w).le ha0.le hγ.le hγ0.le]
  · simp only [him, false_and, iff_false, not_le]
    exact hγ0.trans_le (Complex.arg_nonneg_iff.mpr (not_lt.mp him))

lemma sa_arg_lt {γ : ℝ} (hγ1 : -Real.pi < γ) (hγ2 : γ ≤ Real.pi) (hc : SA.Const ∅ (Real.cos γ)) :
    SA ∅ (fun w : ℂ => w ≠ 0 ∧ Complex.arg w < γ) := by
  have hc' : SA ∅ (fun _ : ℂ => Real.cos γ) := SA.const hc
  by_cases h0 : 0 ≤ γ
  · have e : (fun w : ℂ => w ≠ 0 ∧ Complex.arg w < γ) =
        fun w => w ≠ 0 ∧ (w.im < 0 ∨ (0 ≤ w.im ∧ ‖w‖ * Real.cos γ < w.re)) := by
      funext w; apply propext
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, (arg_lt_iff_pos h0 hγ2 hw).mp h⟩,
        fun ⟨hw, h⟩ => ⟨hw, (arg_lt_iff_pos h0 hγ2 hw).mpr h⟩⟩
    rw [e]; sadef
  · push Not at h0
    have e : (fun w : ℂ => w ≠ 0 ∧ Complex.arg w < γ) =
        fun w => w ≠ 0 ∧ (w.im < 0 ∧ w.re < ‖w‖ * Real.cos γ) := by
      funext w; apply propext
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, (arg_lt_iff_neg h0 hγ1 hw).mp h⟩,
        fun ⟨hw, h⟩ => ⟨hw, (arg_lt_iff_neg h0 hγ1 hw).mpr h⟩⟩
    rw [e]; sadef

lemma sa_arg_le {γ : ℝ} (hγ1 : -Real.pi < γ) (hγ2 : γ ≤ Real.pi) (hc : SA.Const ∅ (Real.cos γ)) :
    SA ∅ (fun w : ℂ => w ≠ 0 ∧ Complex.arg w ≤ γ) := by
  have hc' : SA ∅ (fun _ : ℂ => Real.cos γ) := SA.const hc
  by_cases h0 : 0 ≤ γ
  · have e : (fun w : ℂ => w ≠ 0 ∧ Complex.arg w ≤ γ) =
        fun w => w ≠ 0 ∧ (w.im < 0 ∨ (0 ≤ w.im ∧ ‖w‖ * Real.cos γ ≤ w.re)) := by
      funext w; apply propext
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, (arg_le_iff_pos h0 hγ2 hw).mp h⟩,
        fun ⟨hw, h⟩ => ⟨hw, (arg_le_iff_pos h0 hγ2 hw).mpr h⟩⟩
    rw [e]; sadef
  · push Not at h0
    have e : (fun w : ℂ => w ≠ 0 ∧ Complex.arg w ≤ γ) =
        fun w => w ≠ 0 ∧ (w.im < 0 ∧ w.re ≤ ‖w‖ * Real.cos γ) := by
      funext w; apply propext
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, (arg_le_iff_neg h0 hγ1 hw).mp h⟩,
        fun ⟨hw, h⟩ => ⟨hw, (arg_le_iff_neg h0 hγ1 hw).mpr h⟩⟩
    rw [e]; sadef

lemma const_cos {γ : ℝ} (h : Complex.exp (γ * Complex.I) ∈ KZ.Qbar) : SA.Const ∅ (Real.cos γ) := by
  have h1 : SA.Const ∅ (Complex.exp (γ * Complex.I)) :=
    SA.complex_alg (mem_algebraicClosure_iff.1 h)
  have h2 := h1.re
  simpa only [Complex.exp_ofReal_mul_I_re] using h2

lemma sa_openCone {γ₁ γ₂ : ℝ} (h1 : -Real.pi < γ₁) (h12 : γ₁ < γ₂) (h2 : γ₂ ≤ Real.pi)
    (he1 : Complex.exp (γ₁ * Complex.I) ∈ KZ.Qbar) (he2 : Complex.exp (γ₂ * Complex.I) ∈ KZ.Qbar) :
    SA ∅ (· ∈ openCone γ₁ γ₂) := by
  have hl := sa_arg_le h1 (h12.le.trans h2) (const_cos he1)
  have hr := sa_arg_lt (h1.trans h12) h2 (const_cos he2)
  have e : (· ∈ openCone γ₁ γ₂) =
      fun w : ℂ => (w ≠ 0 ∧ Complex.arg w < γ₂) ∧ ¬ (w ≠ 0 ∧ Complex.arg w ≤ γ₁) := by
    funext w; apply propext
    simp only [openCone, mem_ofPred_eq]
    constructor
    · rintro ⟨hw, ha, hb⟩; exact ⟨⟨hw, hb⟩, fun h => absurd h.2 (not_le.mpr ha)⟩
    · rintro ⟨⟨hw, hb⟩, h⟩; exact ⟨hw, not_le.mp fun h' => h ⟨hw, h'⟩, hb⟩
  rw [e]; sadef

/-! ## `f̃` and the compactified graph -/

/-- `|z|² = Σ_j |z_j|²`. -/
def Nn (z : Fin n → ℂ) : ℝ := ∑ j, Complex.normSq (z j)

lemma Nn_nonneg (z : Fin n → ℂ) : 0 ≤ Nn z :=
  Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

lemma normSq_le_Nn (z : Fin n → ℂ) (j : Fin n) : Complex.normSq (z j) ≤ Nn z :=
  Finset.single_le_sum (f := fun j => Complex.normSq (z j)) (fun j _ => Complex.normSq_nonneg _)
    (Finset.mem_univ j)

lemma continuous_Nn : Continuous (Nn (n := n)) := by
  unfold Nn; exact continuous_finsetSum _ fun j _ => Complex.continuous_normSq.comp (continuous_apply j)

lemma sa_Nn : SA ∅ (Nn (n := n)) := by unfold Nn; sadef

/-- `f̃(w) = w/√(1+|w|²)`. -/
def tl (w : ℂ) : ℂ := w / ((√(1 + Complex.normSq w) : ℝ) : ℂ)

lemma sqrt_one_add_pos {x : ℝ} (hx : 0 ≤ x) : 0 < √(1 + x) := Real.sqrt_pos.mpr (by linarith)

lemma norm_tl (w : ℂ) : ‖tl w‖ = ‖w‖ / √(1 + Complex.normSq w) := by
  rw [tl, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma norm_tl_le (w : ℂ) : ‖tl w‖ ≤ ‖w‖ := by
  rw [norm_tl]
  exact div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by linarith [Complex.normSq_nonneg w]))

lemma norm_tl_lt_one (w : ℂ) : ‖tl w‖ < 1 := by
  rw [norm_tl, div_lt_one (sqrt_one_add_pos (Complex.normSq_nonneg w)),
    Real.lt_sqrt (norm_nonneg _), Complex.normSq_eq_norm_sq]
  linarith

lemma norm_le_two_tl {w : ℂ} (h : ‖tl w‖ ≤ 1/2) : ‖w‖ ≤ 2 * ‖tl w‖ := by
  rw [norm_tl] at h ⊢
  have hs := sqrt_one_add_pos (Complex.normSq_nonneg w)
  have hs2 : √(1 + Complex.normSq w) ^ 2 = 1 + ‖w‖ ^ 2 := by
    rw [Real.sq_sqrt (by linarith [Complex.normSq_nonneg w]), Complex.normSq_eq_norm_sq]
  set a := ‖w‖
  set r := √(1 + Complex.normSq w)
  have ha : 0 ≤ a := norm_nonneg _
  rw [div_le_iff₀ hs] at h
  have hr2 : r ≤ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 1/2 * r + a)]
  rw [mul_div_assoc', le_div_iff₀ hs]
  nlinarith

lemma tl_eq (w : ℂ) : tl w = (((√(1 + Complex.normSq w))⁻¹ : ℝ) : ℂ) * w := by
  rw [tl, div_eq_inv_mul, Complex.ofReal_inv]

lemma tl_mem_openCone {γ₁ γ₂ : ℝ} (w : ℂ) : tl w ∈ openCone γ₁ γ₂ ↔ w ∈ openCone γ₁ γ₂ := by
  have hr : 0 < (√(1 + Complex.normSq w))⁻¹ :=
    inv_pos.mpr (sqrt_one_add_pos (Complex.normSq_nonneg w))
  have hne : tl w ≠ 0 ↔ w ≠ 0 := by
    rw [tl_eq]; simp [(sqrt_one_add_pos (Complex.normSq_nonneg w)).ne']
  change (tl w ≠ 0 ∧ _ ∧ _) ↔ (w ≠ 0 ∧ _ ∧ _)
  rw [hne, tl_eq, Complex.arg_real_mul _ hr]

lemma continuous_tl : Continuous tl :=
  continuous_id.div (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (continuous_const.add Complex.continuous_normSq))) fun w =>
      Complex.ofReal_ne_zero.mpr (sqrt_one_add_pos (Complex.normSq_nonneg w)).ne'

lemma continuous_tl_ev (f : MvPolynomial (Fin n) ℂ) : Continuous fun z => tl (ev f z) :=
  continuous_tl.comp (MvPolynomial.continuous_eval f)

/-- The compactifying map `z ↦ (z/√(1+|z|²), f̃(f z))`. -/
def Phi (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : (Fin n → ℂ) × ℂ :=
  (fun j => z j / ((√(1 + Nn z) : ℝ) : ℂ), tl (ev f z))

/-- Its inverse on the finite part. -/
def Pinv (y : Fin n → ℂ) : Fin n → ℂ := fun j => y j / ((√(1 - Nn y) : ℝ) : ℂ)

lemma Nn_div (z : Fin n → ℂ) (r : ℝ) : Nn (fun j => z j / (r : ℂ)) = Nn z / r ^ 2 := by
  simp only [Nn, Complex.normSq_div, Complex.normSq_ofReal, Finset.sum_div, sq]

lemma Nn_Phi (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    Nn (Phi f z).1 = Nn z / (1 + Nn z) := by
  rw [Phi, Nn_div, Real.sq_sqrt (by linarith [Nn_nonneg z])]

lemma Nn_Phi_lt (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : Nn (Phi f z).1 < 1 := by
  rw [Nn_Phi, div_lt_one (by linarith [Nn_nonneg z])]; linarith

lemma Pinv_Phi (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : Pinv (Phi f z).1 = z := by
  have h0 := Nn_nonneg z
  have hr : 0 < √(1 + Nn z) := sqrt_one_add_pos h0
  have h1 : (1 + Nn z) ≠ 0 := by linarith
  have e : √(1 - Nn (Phi f z).1) = (√(1 + Nn z))⁻¹ := by
    rw [Nn_Phi, ← Real.sqrt_inv]
    congr 1
    field_simp
    ring
  funext j
  have hc : ((√(1 + Nn z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [Pinv, e, Complex.ofReal_inv]
  change z j / ((√(1 + Nn z) : ℝ) : ℂ) / ((√(1 + Nn z) : ℝ) : ℂ)⁻¹ = z j
  field_simp

lemma continuous_Phi (f : MvPolynomial (Fin n) ℂ) : Continuous (Phi f) := by
  refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_tl_ev f)
  refine (continuous_apply j).div (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (continuous_const.add continuous_Nn))) fun z => ?_
  exact Complex.ofReal_ne_zero.mpr (sqrt_one_add_pos (Nn_nonneg z)).ne'

lemma continuousOn_Pinv : ContinuousOn (Pinv (n := n)) {y | Nn y < 1} := by
  refine continuousOn_pi.mpr fun j => ?_
  refine (continuous_apply j).continuousOn.div (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_Nn))).continuousOn fun y hy => ?_
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hy)).ne'

lemma norm_Phi_le (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : ‖Phi f z‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_) (norm_tl_lt_one _).le
  have hr := sqrt_one_add_pos (Nn_nonneg z)
  change ‖z j / ((√(1 + Nn z) : ℝ) : ℂ)‖ ≤ 1
  rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_le_one hr]
  have : ‖z j‖ ^ 2 ≤ Nn z := by rw [← Complex.normSq_eq_norm_sq]; exact normSq_le_Nn z j
  rw [show ‖z j‖ = √(‖z j‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The compactified graph `𝒢 = closure {(z/√(1+|z|²), f̃(f z))}`. -/
def Gr (f : MvPolynomial (Fin n) ℂ) : Set ((Fin n → ℂ) × ℂ) := closure (range (Phi f))

lemma Phi_mem_Gr (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : Phi f z ∈ Gr f :=
  subset_closure (mem_range_self z)

lemma isCompact_Gr (f : MvPolynomial (Fin n) ℂ) : IsCompact (Gr f) :=
  (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure
    (closure_minimal (by rintro _ ⟨z, rfl⟩; simpa using norm_Phi_le f z) Metric.isClosed_closedBall)

/-- The finite part of `𝒢` is the graph. -/
lemma Gr_eq (f : MvPolynomial (Fin n) ℂ) {p : (Fin n → ℂ) × ℂ} (hp : p ∈ Gr f)
    (h1 : Nn p.1 < 1) : p = Phi f (Pinv p.1) := by
  have := Set.EqOn.of_subset_closure (f := id) (g := fun p => Phi f (Pinv p.1))
    (s := range (Phi f)) (t := Gr f ∩ {p | Nn p.1 < 1}) ?_ continuousOn_id ?_ ?_ inter_subset_left
  · exact this ⟨hp, h1⟩
  · rintro _ ⟨z, rfl⟩; simp [Pinv_Phi]
  · exact (continuous_Phi f).comp_continuousOn
      (continuousOn_Pinv.comp continuous_fst.continuousOn fun p hp => hp.2)
  · rintro _ ⟨z, rfl⟩; exact ⟨Phi_mem_Gr f z, Nn_Phi_lt f z⟩

lemma sa_Phi {f : MvPolynomial (Fin n) ℂ} (hf : ∀ d, IsAlgebraic ℚ (f.coeff d)) : SA ∅ (Phi f) := by
  have hev : SA ∅ (fun z : Fin n → ℂ => eval z f) := Problem26.S1.sa_eval_poly hf
  unfold Phi tl ev Nn; sadef

lemma sa_Pinv : SA ∅ (Pinv (n := n)) := by unfold Pinv Nn; sadef

lemma sa_Gr {f : MvPolynomial (Fin n) ℂ} (hf : ∀ d, IsAlgebraic ℚ (f.coeff d)) :
    SA ∅ (· ∈ Gr f) := by
  have h := (sa_Phi hf).range
  have e : (· ∈ Gr f) = fun p => ∀ ε > (0:ℝ), ∃ q ∈ range (Phi f), dist p q < ε := by
    funext p; exact propext Metric.mem_closure_iff
  rw [e]; sadef

/-! ## The space `𝒢`, the triangulated family, the extension of `H` -/

/-- `𝒢` as a type. -/
abbrev Xs (f : MvPolynomial (Fin n) ℂ) := {p : (Fin n → ℂ) × ℂ // p ∈ Gr f}

lemma snd_eq_tl {f : MvPolynomial (Fin n) ℂ} {x : Xs f} (hx : Nn x.1.1 < 1) :
    x.1.2 = tl (ev f (Pinv x.1.1)) :=
  congrArg Prod.snd (Gr_eq f x.2 hx)

/-- The family: finite part, `f̃⁻¹(V)`, the flats `{z_j = 0}`, `{z_j = 1}`. -/
def fam (f : MvPolynomial (Fin n) ℂ) (γ₁ γ₂ : ℝ) : Option (Option (Fin n × Bool)) → Set (Xs f)
  | none => {x | Nn x.1.1 < 1}
  | some none => {x | x.1.2 ∈ openCone γ₁ γ₂}
  | some (some (j, b)) => {x | Nn x.1.1 < 1 ∧ Pinv x.1.1 j = if b then 1 else 0}

lemma sa_fam (f : MvPolynomial (Fin n) ℂ) {γ₁ γ₂ : ℝ} (h1 : -Real.pi < γ₁) (h12 : γ₁ < γ₂)
    (h2 : γ₂ ≤ Real.pi) (he1 : Complex.exp (γ₁ * Complex.I) ∈ KZ.Qbar)
    (he2 : Complex.exp (γ₂ * Complex.I) ∈ KZ.Qbar) : ∀ b, SA ∅ (· ∈ fam f γ₁ γ₂ b) := by
  have hN := sa_Nn (n := n)
  have hP := sa_Pinv (n := n)
  have hc := sa_openCone h1 h12 h2 he1 he2
  rintro (_ | _ | ⟨j, b⟩)
  · change SA ∅ (fun x : Xs f => Nn x.1.1 < 1); sadef
  · change SA ∅ (fun x : Xs f => x.1.2 ∈ openCone γ₁ γ₂)
    exact hc.comp (SA.self.val.snd)
  · change SA ∅ (fun x : Xs f => Nn x.1.1 < 1 ∧ Pinv x.1.1 j = if b then 1 else 0)
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> sadef

section Ext

variable {X : Type} [TopologicalSpace X] [SACoord X] (U : Set X) (H : I × U → U)

open Classical in
/-- `H` extended by the identity off `U`, with time clamped to `[0,1]`. -/
def Hext (t : ℝ) (x : X) : X :=
  if h : x ∈ U then (H (projIcc 0 1 zero_le_one t, ⟨x, h⟩)).val else x

lemma Hext_pos {t : ℝ} {x : X} (h : x ∈ U) :
    Hext U H t x = (H (projIcc 0 1 zero_le_one t, ⟨x, h⟩)).val := dif_pos h

lemma Hext_of_nonpos (h0 : ∀ u, H (0,u) = u) {t : ℝ} (ht : t ≤ 0) (x : X) : Hext U H t x = x := by
  unfold Hext
  split_ifs with h
  · have e : projIcc (0:ℝ) 1 zero_le_one t = 0 := Subtype.ext (by simp [coe_projIcc, ht])
    rw [e, h0]
  · rfl

lemma projIcc_ne_one {t : ℝ} (ht : t < 1) : projIcc (0:ℝ) 1 zero_le_one t ≠ 1 := by
  intro e
  have h := congrArg Subtype.val e
  rw [coe_projIcc, Set.Icc.coe_one, min_eq_right ht.le] at h
  exact absurd h (max_lt one_pos ht).ne

lemma Hext_mem {S : Set X} (hpres : ∀ t : I, t ≠ 1 → ∀ u, ((H (t,u)).val ∈ S ↔ u.val ∈ S))
    {t : ℝ} (ht : t < 1) (x : X) : Hext U H t x ∈ S ↔ x ∈ S := by
  unfold Hext
  split_ifs with h
  · exact hpres _ (projIcc_ne_one ht) ⟨x, h⟩
  · rfl

lemma sa_Hext (hU : SA ∅ (· ∈ U)) (hH : SA ∅ H) :
    SA ∅ (fun p : ℝ × X => Hext U H p.1 p.2) := by
  have hp : SA ∅ (fun t : ℝ => projIcc (0:ℝ) 1 zero_le_one t) := by
    rw [SA.subtype_iff]; simp only [coe_projIcc]; sadef
  unfold Hext
  apply SA.dite_classical
  · exact hU.comp SA.self.snd
  · exact (hH.comp ((hp.comp SA.self.val.fst).prod_mk
      (SA.subtype_mk SA.self.val.snd fun y => y.2))).val
  · exact SA.self.val.snd

end Ext

/-! ## The contraction `G` -/

variable (f : MvPolynomial (Fin n) ℂ)

/-- The cut-off `β = clamp(2 - |f̃(f z)|/δ₁)` (`δ₁ = q ∈ ℚ`). -/
def beta (q : ℚ) (z : Fin n → ℂ) : ℝ := max 0 (min 1 (2 - ‖tl (ev f z)‖ / (q : ℝ)))

/-- The point `Phi z` of `𝒢`. -/
def pz (z : Fin n → ℂ) : Xs f := ⟨Phi f z, Phi_mem_Gr f z⟩

/-- `(s, z) ↦ H(s·β(z), Phi z)`. -/
def qmap (q : ℚ) (U : Set (Xs f)) (H : I × U → U) (p : ℝ × (Fin n → ℂ)) : Xs f :=
  Hext U H (max p.1 0 * beta f q p.2) (pz f p.2)

open Classical in
/-- `G(s, z) = Pinv(H(s·β(z), Phi z))` for `s < 1`, `G(s, z) = z` otherwise. -/
def Gmap (q : ℚ) (U : Set (Xs f)) (H : I × U → U) (p : ℝ × (Fin n → ℂ)) : Fin n → ℂ :=
  if p.1 < 1 then Pinv (qmap f q U H p).1.1 else p.2

variable {f}

lemma beta_nonneg (q : ℚ) (z : Fin n → ℂ) : 0 ≤ beta f q z := le_max_left _ _

lemma beta_le_one (q : ℚ) (z : Fin n → ℂ) : beta f q z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma beta_eq_one {q : ℚ} (hq : (0:ℝ) < q) {z : Fin n → ℂ} (h : ‖tl (ev f z)‖ ≤ q) :
    beta f q z = 1 := by
  have : 1 ≤ 2 - ‖tl (ev f z)‖ / (q:ℝ) := by
    have := (div_le_one hq).mpr h; linarith
  simp [beta, min_eq_left this]

lemma beta_eq_zero {q : ℚ} (hq : (0:ℝ) < q) {z : Fin n → ℂ} (h : 2 * (q:ℝ) ≤ ‖tl (ev f z)‖) :
    beta f q z = 0 := by
  have : 2 - ‖tl (ev f z)‖ / (q:ℝ) ≤ 0 := by
    have := (le_div_iff₀ hq).mpr h; linarith
  simp only [beta]
  exact max_eq_left ((min_le_right _ _).trans this)

lemma time_lt_one (q : ℚ) {s : ℝ} (hs : s < 1) (z : Fin n → ℂ) : max s 0 * beta f q z < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right (le_max_right _ _) (beta_le_one q z))
    (max_lt hs one_pos)

lemma continuous_qmap {q : ℚ} (hq : (0:ℝ) < q) {U : Set (Xs f)} {H : I × U → U}
    (hUo : IsOpen U) (hHc : Continuous H) (hH0 : ∀ u, H (0,u) = u)
    (hU2 : ∀ x : Xs f, ‖x.1.2‖ ≤ 2 * q → x ∈ U) : Continuous (qmap f q U H) := by
  have hτ : Continuous fun p : ℝ × (Fin n → ℂ) => max p.1 0 * beta f q p.2 := by
    have h1 : Continuous fun p : ℝ × (Fin n → ℂ) => ‖tl (ev f p.2)‖ :=
      continuous_norm.comp ((continuous_tl_ev f).comp continuous_snd)
    exact (continuous_fst.max continuous_const).mul (continuous_const.max
      (continuous_const.min (continuous_const.sub (h1.div_const _))))
  have hpz : Continuous (pz f) := (continuous_Phi f).subtype_mk _
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : pz f p.2 ∈ U
  · have hO : IsOpen {p : ℝ × (Fin n → ℂ) | pz f p.2 ∈ U} := hUo.preimage (hpz.comp continuous_snd)
    have hcont : ContinuousOn (qmap f q U H) {p | pz f p.2 ∈ U} := by
      rw [continuousOn_iff_continuous_restrict]
      refine (continuous_subtype_val.comp (hHc.comp (Continuous.prodMk
        (continuous_projIcc.comp (hτ.comp continuous_subtype_val))
        ((hpz.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
          (fun y : {p : ℝ × (Fin n → ℂ) | pz f p.2 ∈ U} => y.2))))).congr
        (fun y => (Hext_pos U H y.2).symm)
    exact hcont.continuousAt (hO.mem_nhds hp)
  · have hlt : 2 * (q:ℝ) < ‖tl (ev f p.2)‖ := by
      by_contra h; exact hp (hU2 _ (not_lt.mp h))
    have hO : IsOpen {p : ℝ × (Fin n → ℂ) | 2 * (q:ℝ) < ‖tl (ev f p.2)‖} :=
      isOpen_lt continuous_const (continuous_norm.comp ((continuous_tl_ev f).comp continuous_snd))
    have heq : (fun p : ℝ × (Fin n → ℂ) => pz f p.2) =ᶠ[𝓝 p] qmap f q U H := by
      filter_upwards [hO.mem_nhds hlt] with p' hp'
      rw [qmap, beta_eq_zero hq hp'.le, mul_zero, Hext_of_nonpos U H hH0 le_rfl]
    exact (hpz.comp continuous_snd).continuousAt.congr heq

/-! ## Main theorem -/

/-- **S3** holds for every `n` (paper, Proposition 10.1). -/
theorem s3Contract (n : ℕ) : S3Contract n := by
  intro f hf γ₁ γ₂ h1 h12 h2 he1 he2
  have hfa : ∀ d, IsAlgebraic ℚ (f.coeff d) := fun d => mem_algebraicClosure_iff.1 (hf d)
  haveI : SASpace ∅ (Xs f) := SASpace.subtype (sa_Gr hfa)
  haveI : CompactSpace (Xs f) := isCompact_iff_compactSpace.mp (isCompact_Gr f)
  obtain ⟨U, hUo, hUsa, H, hHc, hHsa, hH0, hpres, hconv, m, hm, hmU⟩ :=
    contraction_core (X := Xs f) (fun x => x.1.2) (continuous_snd.comp continuous_subtype_val)
      (by sadef) (fam f γ₁ γ₂) (sa_fam f h1 h12 h2 he1 he2)
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0:ℝ) < min (m/3) (1/4) by positivity)
  have hqm : 2 * (q:ℝ) < m := by have := min_le_left (m/3) (1/4); linarith
  have hq4 : (q:ℝ) ≤ 1/4 := by have := min_le_right (m/3) (1/4); linarith
  have hU2 : ∀ x : Xs f, ‖x.1.2‖ ≤ 2 * q → x ∈ U := fun x hx => (hmU x (by linarith)).1
  have hqc := continuous_qmap hq0 hUo hHc hH0 hU2
  -- the finite part is preserved
  have hfin : ∀ {t : ℝ}, t < 1 → ∀ z, Nn (Hext U H t (pz f z)).1.1 < 1 := fun ht z =>
    (Hext_mem U H (S := fam f γ₁ γ₂ none) (fun t ht u => hpres t ht u none) ht (pz f z)).mpr
      (Nn_Phi_lt f z)
  have hG : ∀ {s : ℝ}, s < 1 → ∀ z, Gmap f q U H (s, z) =
      Pinv (Hext U H (max s 0 * beta f q z) (pz f z)).1.1 := fun hs z => if_pos hs
  -- value of `f` at `G`
  have hval : ∀ {s : ℝ}, s < 1 → ∀ z,
      tl (ev f (Gmap f q U H (s, z))) = (Hext U H (max s 0 * beta f q z) (pz f z)).1.2 :=
    fun hs z => by rw [hG hs, ← snd_eq_tl (hfin (time_lt_one q hs z) z)]
  refine ⟨q, hq0, Gmap f q U H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- SA
    have hev : SA ∅ (fun p : ℝ × (Fin n → ℂ) => eval p.2 f) :=
      (Problem26.S1.sa_eval_poly hfa).comp SA.self.snd
    have hβ : SA ∅ (fun p : ℝ × (Fin n → ℂ) => max p.1 0 * beta f q p.2) := by
      unfold beta tl ev; sadef
    have hpz : SA ∅ (fun p : ℝ × (Fin n → ℂ) => pz f p.2) :=
      SA.subtype_mk ((sa_Phi hfa).comp SA.self.snd) _
    have hqs : SA ∅ (qmap f q U H) := (sa_Hext U H hUsa hHsa).comp (hβ.prod_mk hpz)
    have hP := sa_Pinv (n := n)
    unfold Gmap; sadef
  · -- measurable
    have hg1 : ContinuousOn (fun p => Pinv (qmap f q U H p).1.1) {p : ℝ × (Fin n → ℂ) | p.1 < 1} :=
      continuousOn_Pinv.comp (continuous_fst.comp (continuous_subtype_val.comp hqc)).continuousOn
        (fun p hp => hfin (time_lt_one q hp p.2) p.2)
    have e : Gmap f q U H = Set.piecewise {p : ℝ × (Fin n → ℂ) | p.1 < 1}
        (fun p => Pinv (qmap f q U H p).1.1) Prod.snd := by
      funext p; simp only [Gmap, Set.piecewise, mem_setOf_eq]
    rw [e]
    exact hg1.measurable_piecewise continuous_snd.continuousOn
      (measurableSet_lt measurable_fst measurable_const)
  · -- continuous on `[0,1) × ℂ^n`
    have hg1 : ContinuousOn (fun p => Pinv (qmap f q U H p).1.1) {p : ℝ × (Fin n → ℂ) | p.1 < 1} :=
      continuousOn_Pinv.comp (continuous_fst.comp (continuous_subtype_val.comp hqc)).continuousOn
        (fun p hp => hfin (time_lt_one q hp p.2) p.2)
    exact (hg1.mono fun p hp => hp.1.2).congr fun p hp => if_pos hp.1.2
  · -- `G(0, ·) = id`
    intro z
    rw [hG zero_lt_one, max_self, zero_mul, Hext_of_nonpos U H hH0 le_rfl]
    exact Pinv_Phi f z
  · -- flats
    intro s hs z j hj
    have ht := time_lt_one (f := f) q hs.2 z
    rcases hj with hj | hj
    · have hmem : pz f z ∈ fam f γ₁ γ₂ (some (some (j, false))) :=
        ⟨Nn_Phi_lt f z, by simp [pz, Pinv_Phi, hj]⟩
      have := ((Hext_mem U H (fun t ht u => hpres t ht u _) ht (pz f z)).mpr hmem).2
      rw [hG hs.2, hj]; simpa using this
    · have hmem : pz f z ∈ fam f γ₁ γ₂ (some (some (j, true))) :=
        ⟨Nn_Phi_lt f z, by simp [pz, Pinv_Phi, hj]⟩
      have := ((Hext_mem U H (fun t ht u => hpres t ht u _) ht (pz f z)).mpr hmem).2
      rw [hG hs.2, hj]; simpa using this
  · -- no new points over `V`
    intro s hs z hz
    have ht := time_lt_one (f := f) q hs.2 z
    have h1 : Hext U H (max s 0 * beta f q z) (pz f z) ∈ fam f γ₁ γ₂ (some none) := by
      change (Hext U H _ (pz f z)).1.2 ∈ openCone γ₁ γ₂
      rw [← hval hs.2 z, tl_mem_openCone]; exact hz
    have h2 := (Hext_mem U H (fun t ht u => hpres t ht u _) ht (pz f z)).mp h1
    change tl (ev f z) ∈ openCone γ₁ γ₂ at h2
    exact (tl_mem_openCone _).mp h2
  · -- uniform convergence
    intro ε hε
    obtain ⟨η, hη, hconvη⟩ := hconv (min (ε/2) (1/2)) (by positivity)
    refine ⟨1 - η/2, by linarith, fun s hs z hz => ?_⟩
    have hz' : ‖tl (ev f z)‖ < q := (norm_tl_le _).trans_lt hz
    have hU : pz f z ∈ U := hU2 _ (by change ‖tl (ev f z)‖ ≤ _; linarith)
    have hb : beta f q z = 1 := beta_eq_one hq0 hz'.le
    have key := hconvη (projIcc 0 1 zero_le_one (max s 0)) (by
      rw [coe_projIcc]
      have : s ≤ max 0 (min 1 (max s 0)) :=
        le_max_of_le_right (le_min hs.2.le (le_max_left _ _))
      linarith [hs.1]) ⟨pz f z, hU⟩
    have hv := hval hs.2 z
    rw [hb, mul_one, Hext_pos U H hU] at hv
    rw [← hv] at key
    have hsmall : ‖tl (ev f (Gmap f q U H (s, z)))‖ ≤ 1/2 :=
      key.le.trans (min_le_right _ _)
    calc ‖ev f (Gmap f q U H (s, z))‖ ≤ 2 * ‖tl (ev f (Gmap f q U H (s, z)))‖ :=
          norm_le_two_tl hsmall
      _ < 2 * min (ε/2) (1/2) := by linarith
      _ ≤ ε := by linarith [min_le_left (ε/2) (1/2)]
  · -- far-field bound
    intro s hs z
    by_cases hb : beta f q z = 0
    · rw [hG hs.2, hb, mul_zero, Hext_of_nonpos U H hH0 le_rfl, show (pz f z).1 = Phi f z from rfl,
        Pinv_Phi]
      exact le_max_left _ _
    · have hlt : ‖tl (ev f z)‖ < m := by
        by_contra h
        exact hb (beta_eq_zero hq0 (by push Not at h; linarith))
      obtain ⟨hx, hpath⟩ := hmU (pz f z) hlt
      have hv := hval hs.2 z
      rw [Hext_pos U H hx] at hv
      have hsmall : ‖tl (ev f (Gmap f q U H (s, z)))‖ ≤ 1/2 := by
        rw [hv]; exact (hpath _).le
      calc ‖ev f (Gmap f q U H (s, z))‖ ≤ 2 * ‖tl (ev f (Gmap f q U H (s, z)))‖ :=
            norm_le_two_tl hsmall
        _ ≤ 1 := by linarith
        _ ≤ max ‖ev f z‖ 1 := le_max_right _ _

end Problem26.Thimble.S3
