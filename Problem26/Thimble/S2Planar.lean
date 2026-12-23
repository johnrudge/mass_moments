module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# S2, planar part: the perturbed radial contraction cannot end in the cone above `δ`

`s_{k+1} ≈ (1 - h χ(s_k)) s_k` with error `≤ E` per step; `χ = 1` near the cone above `δ₀/2`.
Backward argument (no Lipschitz bound on `χ` is needed). This is "the planar argument" in the proof
of Proposition 9.1 of the paper.
-/

@[expose] public section
noncomputable section

namespace Problem26.Thimble.S2

/-- `|a/|a| - b/|b|| ≤ 2 |a - b| / |a|`. -/
theorem norm_unit_sub_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ)‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hsplit : a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ) =
      (a - b) / (‖a‖ : ℂ) + b * (((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) : ℝ) : ℂ) := by
    have h1 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
    have h2 : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb'.ne'
    push_cast
    field_simp
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos ha', abs_div, abs_of_pos (mul_pos ha' hb')]
  have h3 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  have h4 : ‖b‖ * (|‖b‖ - ‖a‖| / (‖a‖ * ‖b‖)) = |‖b‖ - ‖a‖| / ‖a‖ := by
    field_simp
  rw [h4]
  have h5 : |‖b‖ - ‖a‖| / ‖a‖ ≤ ‖a - b‖ / ‖a‖ := div_le_div_of_nonneg_right h3 ha'.le
  calc ‖a - b‖ / ‖a‖ + |‖b‖ - ‖a‖| / ‖a‖ ≤ ‖a - b‖ / ‖a‖ + ‖a - b‖ / ‖a‖ := by linarith
    _ = 2 * ‖a - b‖ / ‖a‖ := by ring

theorem unit_smul {c : ℝ} (hc : 0 < c) (s : ℂ) :
    ((c : ℂ) * s) / (‖(c : ℂ) * s‖ : ℂ) = s / (‖s‖ : ℂ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  rw [mul_div_mul_left _ _ this]

/-- **Planar lemma.** -/
theorem planar (χ : ℂ → ℝ) (A : Set ℂ) (s : ℕ → ℂ) (K : ℕ) {h δ δ₀ R η E : ℝ}
    (hχ0 : ∀ w, 0 ≤ χ w) (hχ1 : ∀ w, χ w ≤ 1) (hh : 0 < h) (hh1 : h < 1) (hδ₀ : 0 < δ₀)
    (hE : 0 ≤ E) (hKE1 : K * E ≤ δ - δ₀) (hKE2 : K * E ≤ 1) (hKE3 : 2 * (K * E) < η * δ₀)
    (hstep : ∀ k < K, ‖s (k + 1) - ((1 - h * χ (s k) : ℝ) : ℂ) * s k‖ ≤ E)
    (hs0 : ‖s 0‖ ≤ R) (hK : (1 - h) ^ K * R < δ₀)
    (hone : ∀ w : ℂ, δ₀ / 2 ≤ ‖w‖ → ‖w‖ ≤ R + 1 → (∃ a ∈ A, ‖w / (‖w‖ : ℂ) - a‖ < η) → χ w = 1)
    (hsK : δ ≤ ‖s K‖) (hAK : s K / (‖s K‖ : ℂ) ∈ A) : False := by
  have hc0 : ∀ w, 0 < 1 - h * χ w := fun w => by nlinarith [hχ1 w, hχ0 w]
  have hc1 : ∀ w, 1 - h * χ w ≤ 1 := fun w => by nlinarith [hχ0 w]
  -- forward bound
  have hfw : ∀ k ≤ K, ‖s k‖ ≤ R + k * E := by
    intro k
    induction k with
    | zero => intro _; simpa using hs0
    | succ k ih =>
      intro hk
      have h1 := hstep k (by omega)
      have h2 : ‖((1 - h * χ (s k) : ℝ) : ℂ) * s k‖ ≤ ‖s k‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc0 _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc1 _)
      have h3 := norm_le_insert' (s (k + 1)) (((1 - h * χ (s k) : ℝ) : ℂ) * s k)
      have := ih (by omega)
      push_cast at this ⊢
      nlinarith
  have hpow1 : ∀ i : ℕ, (1 - h) ^ i ≤ 1 := fun i => pow_le_one₀ (by linarith) (by linarith)
  have hpow0 : ∀ i : ℕ, 0 ≤ (1 - h) ^ i := fun i => pow_nonneg (by linarith) _
  -- backward induction
  have hbw : ∀ i ≤ K, ‖s (K - i) / (‖s (K - i)‖ : ℂ) - s K / (‖s K‖ : ℂ)‖ ≤ 2 * (i * E) / δ₀ ∧
      δ - i * E ≤ (1 - h) ^ i * ‖s (K - i)‖ := by
    intro i
    induction i with
    | zero => intro _; simp [hsK]
    | succ i ih =>
      intro hi
      obtain ⟨ihA, ihB⟩ := ih (by omega)
      set j := K - (i + 1) with hj
      have hj1 : K - i = j + 1 := by omega
      rw [hj1] at ihA ihB
      have hiE : (i : ℝ) * E ≤ K * E :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i ≤ K)) hE
      have hi1E : ((i + 1 : ℕ) : ℝ) * E ≤ K * E :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hE
      push_cast at hi1E
      set c := 1 - h * χ (s j) with hc
      have hcpos : 0 < c := hc0 _
      have hst := hstep j (by omega)
      have hsj1 : δ - i * E ≤ ‖s (j + 1)‖ :=
        ihB.trans (mul_le_of_le_one_left (norm_nonneg _) (hpow1 _))
      have hsj1' : δ₀ ≤ ‖s (j + 1)‖ := by linarith
      have hcs : ‖s (j + 1)‖ - E ≤ c * ‖s j‖ := by
        have := norm_sub_norm_le (s (j + 1)) ((c : ℂ) * s j)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos] at this
        linarith
      have hsj_pos : 0 < c * ‖s j‖ := by linarith
      have hsj : s j ≠ 0 := by
        intro h0; rw [h0, norm_zero, mul_zero] at hsj_pos; exact lt_irrefl _ hsj_pos
      have hsj1ne : s (j + 1) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hsj1'; linarith
      have hcsne : (c : ℂ) * s j ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hcpos.ne') hsj
      -- angle
      have hang : ‖s j / (‖s j‖ : ℂ) - s K / (‖s K‖ : ℂ)‖ ≤ 2 * (((i + 1 : ℕ) : ℝ) * E) / δ₀ := by
        have h1 := norm_unit_sub_le hsj1ne hcsne
        rw [unit_smul hcpos] at h1
        have h2 : 2 * ‖s (j + 1) - (c : ℂ) * s j‖ / ‖s (j + 1)‖ ≤ 2 * E / δ₀ := by
          rw [div_le_div_iff₀ (by linarith) hδ₀]
          have := norm_nonneg (s (j + 1) - (c : ℂ) * s j)
          nlinarith
        have h3 := norm_sub_le_norm_sub_add_norm_sub (s j / (‖s j‖ : ℂ))
          (s (j + 1) / (‖s (j + 1)‖ : ℂ)) (s K / (‖s K‖ : ℂ))
        rw [norm_sub_rev] at h1
        push_cast
        have : 2 * ((i + 1) * E) / δ₀ = 2 * (i * E) / δ₀ + 2 * E / δ₀ := by ring
        rw [this]
        linarith
      refine ⟨hang, ?_⟩
      -- χ(s j) = 1
      have hsjge : δ₀ ≤ ‖s j‖ := by
        have : c * ‖s j‖ ≤ ‖s j‖ := mul_le_of_le_one_left (norm_nonneg _) (hc1 _)
        linarith
      have hsjle : ‖s j‖ ≤ R + 1 := by
        have h1 := hfw j (by omega)
        have : (j : ℝ) * E ≤ K * E :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ K)) hE
        linarith
      have hχj : χ (s j) = 1 := by
        refine hone _ (by linarith) hsjle ⟨_, hAK, ?_⟩
        refine lt_of_le_of_lt hang ?_
        rw [div_lt_iff₀ hδ₀]
        push_cast
        nlinarith
      have hc' : c = 1 - h := by rw [hc, hχj, mul_one]
      rw [hc'] at hcs
      push_cast
      calc δ - (i + 1) * E = (δ - i * E) - E := by ring
        _ ≤ (1 - h) ^ i * ‖s (j + 1)‖ - (1 - h) ^ i * E := by
            have := mul_le_of_le_one_left hE (hpow1 i); linarith
        _ = (1 - h) ^ i * (‖s (j + 1)‖ - E) := by ring
        _ ≤ (1 - h) ^ i * ((1 - h) * ‖s j‖) := mul_le_mul_of_nonneg_left hcs (hpow0 i)
        _ = (1 - h) ^ (i + 1) * ‖s j‖ := by ring
  obtain ⟨-, h0⟩ := hbw K le_rfl
  rw [Nat.sub_self] at h0
  have := mul_le_mul_of_nonneg_left hs0 (hpow0 K)
  linarith

end Problem26.Thimble.S2

end
