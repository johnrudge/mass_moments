module

public import Problem26.Thimble.S2Taylor

/-!
# S2: the angular/radial cut-off `χ`

The angular factor is built from finitely many discs with Gaussian-rational centres and rational
radii, which makes it semialgebraic over `∅`. The paper uses the distance to the arc instead
(see (9.2) there).
-/

open MvPolynomial Filter Topology Set Metric
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace Problem26.Thimble.S2

/-- Gaussian-rational centre of a triple `(a, b, r)`. -/
def cpt (q : ℚ × ℚ × ℚ) : ℂ := ((q.1 : ℝ) : ℂ) + ((q.2.1 : ℝ) : ℂ) * Complex.I

/-- Radius of a triple. -/
def rad (q : ℚ × ℚ × ℚ) : ℝ := (q.2.2 : ℝ)

/-- Bump `= 1` on `B(c_q, r_q/2)`, `= 0` off `B(c_q, r_q)`. -/
def bump (q : ℚ × ℚ × ℚ) (u : ℂ) : ℝ := max 0 (min 1 (2 - 2 * ‖u - cpt q‖ / rad q))

/-- Angular factor. -/
def angc (t : Finset (ℚ × ℚ × ℚ)) (u : ℂ) : ℝ := min 1 (∑ q ∈ t, bump q u)

/-- `s / max(|s|, δ₀/4)` (`= s/|s|` for `|s| ≥ δ₀/4`). -/
def unitc (δ₀ : ℝ) (s : ℂ) : ℂ := s / ((max ‖s‖ (δ₀ / 4) : ℝ) : ℂ)

/-- Radial factor: `= 1` on `[δ₀/2, R+1]`, `= 0` off `(δ₀/4, R+2)`. -/
def radc (δ₀ R r : ℝ) : ℝ := max 0 (min 1 (min (4 * r / δ₀ - 1) (R + 2 - r)))

/-- The cut-off. -/
def chi (t : Finset (ℚ × ℚ × ℚ)) (δ₀ R : ℝ) (s : ℂ) : ℝ := radc δ₀ R ‖s‖ * angc t (unitc δ₀ s)

/-! ## Basic properties -/

theorem bump_nonneg (q : ℚ × ℚ × ℚ) (u : ℂ) : 0 ≤ bump q u := le_max_left _ _

theorem bump_le_one (q : ℚ × ℚ × ℚ) (u : ℂ) : bump q u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem angc_nonneg (t) (u : ℂ) : 0 ≤ angc t u :=
  le_min zero_le_one (Finset.sum_nonneg fun q _ => bump_nonneg q u)

theorem radc_nonneg (δ₀ R r : ℝ) : 0 ≤ radc δ₀ R r := le_max_left _ _

theorem radc_le_one (δ₀ R r : ℝ) : radc δ₀ R r ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem chi_nonneg (t) (δ₀ R : ℝ) (s : ℂ) : 0 ≤ chi t δ₀ R s :=
  mul_nonneg (radc_nonneg _ _ _) (angc_nonneg _ _)

theorem chi_le_one (t) (δ₀ R : ℝ) (s : ℂ) : chi t δ₀ R s ≤ 1 :=
  by
  have := radc_nonneg δ₀ R ‖s‖
  have := radc_le_one δ₀ R ‖s‖
  have := angc_nonneg t (unitc δ₀ s)
  have : angc t (unitc δ₀ s) ≤ 1 := min_le_left _ _
  unfold chi; nlinarith

theorem continuous_chi (t) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (R : ℝ) : Continuous (chi t δ₀ R) := by
  have hu : Continuous (unitc δ₀) := by
    unfold unitc
    refine continuous_id.div (Complex.continuous_ofReal.comp
      (continuous_norm.max continuous_const)) fun s => ?_
    have : 0 < max ‖s‖ (δ₀ / 4) := lt_max_of_lt_right (by positivity)
    exact_mod_cast this.ne'
  have hb : ∀ q : ℚ × ℚ × ℚ, Continuous (bump q) := fun q => by
    unfold bump; fun_prop
  unfold chi radc angc
  refine Continuous.mul (by fun_prop) ?_
  refine continuous_const.min ?_
  exact continuous_finsetSum _ fun q _ => (hb q).comp hu

/-- Support: `χ(s) > 0` gives the radial bounds and a ball containing `s/max(|s|, δ₀/4)`. -/
theorem chi_pos {t} {δ₀ R : ℝ} (hδ₀ : 0 < δ₀) (ht : ∀ q ∈ t, 0 < rad q) {s : ℂ}
    (h : 0 < chi t δ₀ R s) :
    δ₀ / 4 < ‖s‖ ∧ ‖s‖ < R + 2 ∧ ∃ q ∈ t, ‖unitc δ₀ s - cpt q‖ < rad q := by
  unfold chi at h
  have h1 : 0 < radc δ₀ R ‖s‖ := by
    rcases (radc_nonneg δ₀ R ‖s‖).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h; exact absurd h (lt_irrefl _)
  have h2 : 0 < angc t (unitc δ₀ s) := by
    rcases (angc_nonneg t (unitc δ₀ s)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at h; exact absurd h (lt_irrefl _)
  unfold radc at h1
  have h1' : 0 < min 1 (min (4 * ‖s‖ / δ₀ - 1) (R + 2 - ‖s‖)) := by
    by_contra hc; push Not at hc; rw [max_eq_left hc] at h1; exact lt_irrefl _ h1
  have ha : 0 < 4 * ‖s‖ / δ₀ - 1 := lt_of_lt_of_le h1' ((min_le_right _ _).trans (min_le_left _ _))
  have hb : 0 < R + 2 - ‖s‖ := lt_of_lt_of_le h1' ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, by linarith, ?_⟩
  · have : 1 < 4 * ‖s‖ / δ₀ := by linarith
    rw [lt_div_iff₀ hδ₀] at this; linarith
  · unfold angc at h2
    have h3 : 0 < ∑ q ∈ t, bump q (unitc δ₀ s) := lt_of_lt_of_le h2 (min_le_right _ _)
    obtain ⟨q, hq, hpos⟩ : ∃ q ∈ t, 0 < bump q (unitc δ₀ s) := by
      by_contra hc; push Not at hc
      exact absurd h3 (not_lt.2 (Finset.sum_nonpos hc))
    refine ⟨q, hq, ?_⟩
    unfold bump at hpos
    have h4 : 0 < min 1 (2 - 2 * ‖unitc δ₀ s - cpt q‖ / rad q) := by
      by_contra hc; push Not at hc; rw [max_eq_left hc] at hpos; exact lt_irrefl _ hpos
    have h5 : 0 < 2 - 2 * ‖unitc δ₀ s - cpt q‖ / rad q := lt_of_lt_of_le h4 (min_le_right _ _)
    by_contra hc; push Not at hc
    have hr := ht q hq
    have : 1 ≤ ‖unitc δ₀ s - cpt q‖ / rad q := by rw [le_div_iff₀ hr]; linarith
    have h6 : 2 * ‖unitc δ₀ s - cpt q‖ / rad q = 2 * (‖unitc δ₀ s - cpt q‖ / rad q) := by ring
    linarith

theorem unitc_eq {δ₀ : ℝ} {s : ℂ} (h : δ₀ / 4 ≤ ‖s‖) : unitc δ₀ s = s / (‖s‖ : ℂ) := by
  unfold unitc; rw [max_eq_left h]

/-- `χ = 1` where the radial bounds hold and `s/|s|` lies in some `B(c_q, r_q/2)`. -/
theorem chi_eq_one {t} {δ₀ R : ℝ} (hδ₀ : 0 < δ₀) {s : ℂ} (h1 : δ₀ / 2 ≤ ‖s‖) (h2 : ‖s‖ ≤ R + 1)
    {q} (hq : q ∈ t) (hrq : 0 < rad q) (hb : ‖s / (‖s‖ : ℂ) - cpt q‖ < rad q / 2) :
    chi t δ₀ R s = 1 := by
  unfold chi
  have hr : radc δ₀ R ‖s‖ = 1 := by
    unfold radc
    have ha : 1 ≤ 4 * ‖s‖ / δ₀ - 1 := by
      have : 2 ≤ 4 * ‖s‖ / δ₀ := by rw [le_div_iff₀ hδ₀]; linarith
      linarith
    rw [min_eq_left (le_min ha (by linarith)), max_eq_right zero_le_one]
  have hu : unitc δ₀ s = s / (‖s‖ : ℂ) := unitc_eq (by linarith)
  have hbq : bump q (unitc δ₀ s) = 1 := by
    unfold bump
    rw [hu]
    have : 1 ≤ 2 - 2 * ‖s / (‖s‖ : ℂ) - cpt q‖ / rad q := by
      have : 2 * ‖s / (‖s‖ : ℂ) - cpt q‖ / rad q ≤ 1 := by
        rw [div_le_iff₀ hrq]; linarith
      linarith
    rw [min_eq_left this, max_eq_right zero_le_one]
  have ha : angc t (unitc δ₀ s) = 1 := by
    unfold angc
    refine min_eq_left ?_
    rw [← hbq]
    exact Finset.single_le_sum (fun q _ => bump_nonneg q _) hq
  rw [hr, ha, one_mul]

/-! ## Rational covers -/

theorem exists_triple {O : Set ℂ} (hO : IsOpen O) {p : ℂ} (hp : p ∈ O) :
    ∃ q : ℚ × ℚ × ℚ, 0 < rad q ∧ closedBall (cpt q) (rad q) ⊆ O ∧ p ∈ ball (cpt q) (rad q / 2) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO p hp
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show p.re - r / 4 < p.re + r / 4 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show p.im - r / 4 < p.im + r / 4 by linarith)
  refine ⟨(a, b, r), by simpa [rad] using hr0, ?_, ?_⟩
  · have hd : dist (cpt (a, b, r)) p < (r : ℝ) / 2 := by
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      simp only [cpt, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im,
        Complex.mul_im]
      simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add]
      have h1 : |(a : ℝ) - p.re| < r / 4 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      have h2 : |(b : ℝ) - p.im| < r / 4 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      linarith
    intro y hy
    apply hball
    rw [mem_closedBall] at hy
    rw [mem_ball]
    have := dist_triangle y (cpt (a, b, r)) p
    simp only [rad] at hy
    linarith
  · rw [mem_ball, dist_comm]
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [cpt, rad, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im,
      Complex.mul_im]
    simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add]
    have h1 : |(a : ℝ) - p.re| < r / 4 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have h2 : |(b : ℝ) - p.im| < r / 4 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    linarith

theorem exists_cover {A O : Set ℂ} (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ t : Finset (ℚ × ℚ × ℚ), (∀ q ∈ t, 0 < rad q) ∧ (∀ q ∈ t, closedBall (cpt q) (rad q) ⊆ O) ∧
      A ⊆ ⋃ q ∈ t, ball (cpt q) (rad q / 2) := by
  classical
  choose T hT0 hT1 hT2 using fun p : A => exists_triple hO (hAO p.2)
  obtain ⟨u, hu⟩ := hA.elim_finite_subcover (fun p : A => ball (cpt (T p)) (rad (T p) / 2))
    (fun p => isOpen_ball) (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hT2 ⟨p, hp⟩⟩)
  refine ⟨u.image T, ?_, ?_, ?_⟩
  · intro q hq; obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq; exact hT0 p
  · intro q hq; obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq; exact hT1 p
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hu hx)
    exact mem_iUnion₂.2 ⟨T p, Finset.mem_image_of_mem T hp, hxp⟩

/-! ## Semialgebraicity -/

theorem sa_chi (t : Finset (ℚ × ℚ × ℚ)) (δ₀ R : ℚ) :
    Geo.SA ∅ (chi t (δ₀ : ℝ) (R : ℝ)) := by
  unfold chi radc angc bump unitc cpt rad
  sadef

end Problem26.Thimble.S2

end
