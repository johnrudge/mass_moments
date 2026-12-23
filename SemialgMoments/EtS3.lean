module

public import SemialgMoments.Et

/-!
# S3 in `ℂ^N`, preserving `Y` and a bent cone (paper, Proposition 4.6)

The proof of `Problem26.Thimble.S3.s3Contract`, with one more set in the triangulated family (`Y`)
and the cone replaced by its preimage under `mob c`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open Set Topology Filter OAI.NumberTheory.Transcendence Geo MvPolynomial
open Problem26 Problem26.Thimble Problem26.Thimble.S3
open scoped unitInterval

lemma sa_const_Qbar {X : Type*} [SACoord X] {c : ℂ} (hc : c ∈ KZ.Qbar) : SA ∅ (fun _ : X => c) :=
  SA.const (SA.complex_alg (mem_algebraicClosure_iff.1 hc))

lemma sa_mob {c : ℂ} (hc : c ∈ KZ.Qbar) : SA ∅ (mob c) := by
  have h := sa_const_Qbar (X := ℂ) hc
  unfold mob; sadef

variable {n : ℕ}

/-- The family: finite part, the flats `{z_j = 0}`, `{z_j = 1}`, the bent cone, `Y`. -/
def famY (Y : Set (Fin n → ℂ)) (f : MvPolynomial (Fin n) ℂ) (c : ℂ) (γ₁ γ₂ : ℝ) :
    Option ((Fin n × Bool) ⊕ Bool) → Set (Xs f)
  | none => {x | Nn x.1.1 < 1}
  | some (.inl (j, b)) => {x | Nn x.1.1 < 1 ∧ Pinv x.1.1 j = if b then 1 else 0}
  | some (.inr false) => {x | Nn x.1.1 < 1 ∧ mob c (ev f (Pinv x.1.1)) ∈ openCone γ₁ γ₂}
  | some (.inr true) => {x | Nn x.1.1 < 1 ∧ Pinv x.1.1 ∈ Y}

lemma sa_famY {Y : Set (Fin n → ℂ)} (hY : SA ∅ (· ∈ Y)) {f : MvPolynomial (Fin n) ℂ}
    (hfa : ∀ d, IsAlgebraic ℚ (f.coeff d)) {c : ℂ} (hcq : c ∈ KZ.Qbar)
    {γ₁ γ₂ : ℝ} (h1 : -Real.pi < γ₁) (h12 : γ₁ < γ₂)
    (h2 : γ₂ ≤ Real.pi) (he1 : Complex.exp (γ₁ * Complex.I) ∈ KZ.Qbar)
    (he2 : Complex.exp (γ₂ * Complex.I) ∈ KZ.Qbar) : ∀ b, SA ∅ (· ∈ famY Y f c γ₁ γ₂ b) := by
  have hN := sa_Nn (n := n)
  have hP := sa_Pinv (n := n)
  have hc := sa_openCone h1 h12 h2 he1 he2
  have hPx : SA ∅ (fun x : Xs f => Pinv x.1.1) := hP.comp SA.self.val.fst
  have hlt : SA ∅ (fun x : Xs f => Nn x.1.1 < 1) := by sadef
  rintro (_ | ⟨j, b⟩ | b)
  · exact hlt
  · change SA ∅ (fun x : Xs f => Nn x.1.1 < 1 ∧ Pinv x.1.1 j = if b then 1 else 0)
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> sadef
  · cases b
    · exact hlt.and (hc.comp ((sa_mob hcq).comp ((Problem26.S1.sa_eval_poly hfa).comp hPx)))
    · exact hlt.and (hY.comp hPx)

/-- **S3 on `Y`** (paper, Proposition 4.6). -/
theorem etContract : EtContract := by
  intro n Y hY f hf c hc γ₁ γ₂ h1 h12 h2 he1 he2
  have hfa : ∀ d, IsAlgebraic ℚ (f.coeff d) := fun d => mem_algebraicClosure_iff.1 (hf d)
  haveI : SASpace ∅ (Xs f) := SASpace.subtype (sa_Gr hfa)
  haveI : CompactSpace (Xs f) := isCompact_iff_compactSpace.mp (isCompact_Gr f)
  obtain ⟨U, hUo, hUsa, H, hHc, hHsa, hH0, hpres, hconv, m, hm, hmU⟩ :=
    contraction_core (X := Xs f) (fun x => x.1.2) (continuous_snd.comp continuous_subtype_val)
      (by sadef) (famY Y f c γ₁ γ₂) (sa_famY hY hfa hc h1 h12 h2 he1 he2)
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0:ℝ) < min (m/3) (1/4) by positivity)
  have hqm : 2 * (q:ℝ) < m := by have := min_le_left (m/3) (1/4); linarith
  have hq4 : (q:ℝ) ≤ 1/4 := by have := min_le_right (m/3) (1/4); linarith
  have hU2 : ∀ x : Xs f, ‖x.1.2‖ ≤ 2 * q → x ∈ U := fun x hx => (hmU x (by linarith)).1
  have hqc := continuous_qmap hq0 hUo hHc hH0 hU2
  -- the finite part is preserved
  have hfin : ∀ {t : ℝ}, t < 1 → ∀ z, Nn (Hext U H t (pz f z)).1.1 < 1 := fun ht z =>
    (Hext_mem U H (S := famY Y f c γ₁ γ₂ none) (fun t ht u => hpres t ht u none) ht (pz f z)).mpr
      (Nn_Phi_lt f z)
  have hG : ∀ {s : ℝ}, s < 1 → ∀ z, Gmap f q U H (s, z) =
      Pinv (Hext U H (max s 0 * beta f q z) (pz f z)).1.1 := fun hs z => if_pos hs
  -- value of `f` at `G`
  have hval : ∀ {s : ℝ}, s < 1 → ∀ z,
      tl (ev f (Gmap f q U H (s, z))) = (Hext U H (max s 0 * beta f q z) (pz f z)).1.2 :=
    fun hs z => by rw [hG hs, ← snd_eq_tl (hfin (time_lt_one q hs z) z)]
  refine ⟨q, hq0, Gmap f q U H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · -- `Y`
    intro s hs z hz
    have hmem : pz f z ∈ famY Y f c γ₁ γ₂ (some (.inr true)) :=
      ⟨Nn_Phi_lt f z, by simpa [pz, Pinv_Phi] using hz⟩
    have := ((Hext_mem U H (fun t ht u => hpres t ht u _) (time_lt_one (f := f) q hs.2 z)
      (pz f z)).mpr hmem).2
    rw [hG hs.2]; exact this
  · -- flats
    intro s hs z j hj
    have ht := time_lt_one (f := f) q hs.2 z
    rcases hj with hj | hj
    · have hmem : pz f z ∈ famY Y f c γ₁ γ₂ (some (.inl (j, false))) :=
        ⟨Nn_Phi_lt f z, by simp [pz, Pinv_Phi, hj]⟩
      have := ((Hext_mem U H (fun t ht u => hpres t ht u _) ht (pz f z)).mpr hmem).2
      rw [hG hs.2, hj]; simpa using this
    · have hmem : pz f z ∈ famY Y f c γ₁ γ₂ (some (.inl (j, true))) :=
        ⟨Nn_Phi_lt f z, by simp [pz, Pinv_Phi, hj]⟩
      have := ((Hext_mem U H (fun t ht u => hpres t ht u _) ht (pz f z)).mpr hmem).2
      rw [hG hs.2, hj]; simpa using this
  · -- no new points over `V`
    intro s hs z hz
    have ht := time_lt_one (f := f) q hs.2 z
    have h1 : Hext U H (max s 0 * beta f q z) (pz f z) ∈ famY Y f c γ₁ γ₂ (some (.inr false)) :=
      ⟨hfin ht z, by rw [hG hs.2] at hz; exact hz⟩
    have h2 := ((Hext_mem U H (fun t ht u => hpres t ht u _) ht (pz f z)).mp h1).2
    rw [show (pz f z).1 = Phi f z from rfl, Pinv_Phi] at h2
    exact h2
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

end SemialgMoments
