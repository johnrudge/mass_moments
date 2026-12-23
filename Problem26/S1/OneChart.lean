module

public import Problem26.S1.Chart

/-!
# S1, the one-chart lemma

`chart_finite`: in a chart `φ : box → ℂ^n` with `Ready` coordinates (`CoordReady`) and `Ready`
bounded forms `tame (D ∘ φ)`, `Re bnd(F ∘ φ)`, `Im bnd(F ∘ φ)`, the finite limits of `F ∘ φ`
along sequences in the box on which `D ∘ φ → 0` lie in a finite set (`≤ 2^N` values).

Proof: the bounded forms extend to `Gate`s `Ê, ĥ₁, ĥ₂` on the closed cube. A limit point `p` of
the sequence has `Ê p = 0`; since `Ê = laur d · u` with `d ≥ 0`, `Ê` vanishes on a whole
coordinate hyperplane through `p` (`zero_pattern`). `chart_line` gives `LineBound ĥ Ê`, so
`corner_eq` gives `ĥ p = ĥ (corner p)`; and `bnd c = ĥ₁ p + i ĥ₂ p`.
-/

@[expose] public section
noncomputable section

namespace Problem26.S1

open OAI.NumberTheory.Transcendence Rect Set Filter Topology

variable {n N : ℕ}

/-- A bounded `Ready` function that vanishes at a point of the closed cube (through its
continuous extension) vanishes on every point of the closed cube with at least the same zero
coordinates. -/
lemma zero_pattern {E Ê : BoxSpace N → ℝ} (hE : Ready E) (hÊ : Gate Ê) (he : EqOn E Ê box)
    (hb : ∀ x ∈ box, |E x| ≤ 1) {p : BoxSpace N} (hp : p ∈ tile) (hp0 : Ê p = 0) :
    ∀ x ∈ tile, (∀ k, p k = 0 → x k = 0) → Ê x = 0 := by
  rcases hE with h0 | ⟨d, u, hu, hun, hEu⟩
  · intro x hx _
    exact from_box (p := (· = 0)) hÊ.cont isClosed_singleton
      (fun y hy => (he hy).symm.trans (h0 y hy)) x hx
  have hd : 0 ≤ d := by
    by_contra hd
    exact ((show Order d E from ⟨u, hu, hun, hEu⟩).pole hd).unbdd 1 hb
  have hcont : ContinuousOn (fun x => Ê x - laur d x * u x) tile :=
    hÊ.cont.sub ((laur_gate hd).cont.mul hu.cont)
  have hEq : ∀ x ∈ tile, Ê x - laur d x * u x = 0 :=
    from_box (p := (· = 0)) hcont isClosed_singleton fun y hy => by
      rw [← he hy, hEu y hy]; ring
  have hlp : laur d p = 0 := by
    have h1 := hEq p hp
    rw [hp0, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hun p hp)
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hlp
  have hdk : d k ≠ 0 := by
    intro h; rw [h, zpow_zero] at hk; exact one_ne_zero hk
  have hpk : p k = 0 := (zpow_eq_zero_iff hdk).mp hk
  intro x hx hxp
  have hlx : laur d x = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hxp k hpk, zero_zpow _ hdk])
  have := hEq x hx
  rwa [hlx, zero_mul, sub_zero] at this

lemma abs_tame_le {x : ℝ} (hx : 0 ≤ x) : |tame x| ≤ 1 := by
  rw [abs_of_nonneg (tame_nonneg hx)]; exact (tame_lt_one hx).le

/-- Transfer of a line derivative from `f` to a function agreeing with it on the box. -/
lemma hasDerivAt_line_congr {f g : BoxSpace N → ℝ} (he : EqOn f g box) {w : BoxSpace N}
    (hw : w ∈ box) (i : Fin N) {d : ℝ}
    (h : HasDerivAt (fun s => f (Function.update w i s)) d (w i)) :
    HasDerivAt (fun s => g (Function.update w i s)) d (w i) :=
  h.congr_of_eventuallyEq (by
    filter_upwards [eventually_update_mem_box hw i] with s hs
    exact (he hs).symm)

/-- **One-chart lemma.** -/
theorem chart_finite {F : (Fin n → ℂ) → ℂ} {G : Fin n → (Fin n → ℂ) → ℂ} (hF : HasPartials F G)
    {φ : BoxSpace N → Fin n → ℂ} (hφ : CoordReady φ)
    (hD : Ready (fun w => tame (Dfun G (φ w))))
    (hP : Ready (fun w => (bnd (F (φ w))).re)) (hQ : Ready (fun w => (bnd (F (φ w))).im)) :
    ∃ T : Set ℂ, T.Finite ∧ ∀ (w : ℕ → BoxSpace N) (c : ℂ), (∀ k, w k ∈ box) →
      Tendsto (fun k => Dfun G (φ (w k))) atTop (𝓝 0) →
      Tendsto (fun k => F (φ (w k))) atTop (𝓝 c) → c ∈ T := by
  classical
  obtain ⟨Ê, hÊ, hÊe⟩ := hD.gate (C := 1) fun x _ => abs_tame_le (Dfun_nonneg G _)
  obtain ⟨h1, hh1, hh1e⟩ := hP.gate (C := 1) fun x _ =>
    (Complex.abs_re_le_norm _).trans (norm_bnd_le _)
  obtain ⟨h2, hh2, hh2e⟩ := hQ.gate (C := 1) fun x _ =>
    (Complex.abs_im_le_norm _).trans (norm_bnd_le _)
  -- the line bounds
  have hLB : ∀ (h : BoxSpace N → ℝ) (π : ℂ →L[ℝ] ℝ), (∀ z, |π z| ≤ ‖z‖) →
      EqOn (fun w => π (bnd (F (φ w)))) h box → LineBound h Ê := by
    intro h π hπ hhe ε hε
    obtain ⟨C, hC0, hC⟩ := chart_line hF hφ hε
    refine ⟨C, hC0, fun w hw i hwi => ?_⟩
    have hEw : Ê w = tame (Dfun G (φ w)) := (hÊe hw).symm
    refine ⟨hEw ▸ tame_lt_one (Dfun_nonneg G _), ?_⟩
    obtain ⟨d, hd, hdb⟩ := hC w hw i hwi
    refine ⟨π d, hasDerivAt_line_congr hhe hw i (π.hasFDerivAt.comp_hasDerivAt _ hd), ?_⟩
    rw [hEw, tame_div (Dfun_nonneg G _)]
    exact (hπ d).trans hdb
  have hLB1 : LineBound h1 Ê := hLB h1 Complex.reCLM (fun z => Complex.abs_re_le_norm z)
    (fun w hw => by simpa using hh1e hw)
  have hLB2 : LineBound h2 Ê := hLB h2 Complex.imCLM (fun z => Complex.abs_im_le_norm z)
    (fun w hw => by simpa using hh2e hw)
  -- the finite set
  let val : BoxSpace N → ℂ := fun x => ⟨h1 x, h2 x⟩
  let T0 : Set ℂ := range (fun g : Fin N → Bool => val (fun k => if g k then 0 else 1))
  refine ⟨bnd ⁻¹' T0, (Set.finite_range _).preimage bnd_injective.injOn, ?_⟩
  intro w c hw hDl hFl
  obtain ⟨p, hp, ψ, hψ, hlim⟩ := compact_tile.tendsto_subseq (fun k => box_tile (hw k))
  have hlim' : Tendsto (w ∘ ψ) atTop (𝓝[tile] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun k => box_tile (hw _)⟩
  -- values at `p`
  have hEp : Ê p = 0 := by
    have hA : Tendsto (fun k => Ê (w (ψ k))) atTop (𝓝 (Ê p)) :=
      (hÊ.cont p hp).tendsto.comp hlim'
    have hB : Tendsto (fun k => Ê (w (ψ k))) atTop (𝓝 0) := by
      have := (continuous_tame_at_zero.tendsto.comp hDl).comp hψ.tendsto_atTop
      simp only [tame, zero_div] at this ⊢
      refine this.congr fun k => ?_
      simp only [Function.comp_apply]
      rw [← hÊe (hw _)]
    exact tendsto_nhds_unique hA hB
  have hvp : val p = bnd c := by
    have hc : Tendsto (fun k => bnd (F (φ (w (ψ k))))) atTop (𝓝 (bnd c)) :=
      (continuous_bnd.tendsto c).comp (hFl.comp hψ.tendsto_atTop)
    have hA1 : Tendsto (fun k => h1 (w (ψ k))) atTop (𝓝 (h1 p)) :=
      (hh1.cont p hp).tendsto.comp hlim'
    have hA2 : Tendsto (fun k => h2 (w (ψ k))) atTop (𝓝 (h2 p)) :=
      (hh2.cont p hp).tendsto.comp hlim'
    have hB1 : Tendsto (fun k => h1 (w (ψ k))) atTop (𝓝 (bnd c).re) :=
      ((Complex.continuous_re.tendsto _).comp hc).congr fun k => hh1e (hw _)
    have hB2 : Tendsto (fun k => h2 (w (ψ k))) atTop (𝓝 (bnd c).im) :=
      ((Complex.continuous_im.tendsto _).comp hc).congr fun k => hh2e (hw _)
    apply Complex.ext
    · exact tendsto_nhds_unique hA1 hB1
    · exact tendsto_nhds_unique hA2 hB2
  have hz := zero_pattern hD hÊ hÊe (fun x _ => abs_tame_le (Dfun_nonneg G _)) hp hEp
  have e1 := corner_eq hh1.cont hÊ.cont hLB1 hp hz
  have e2 := corner_eq hh2.cont hÊ.cont hLB2 hp hz
  show bnd c ∈ T0
  refine ⟨fun k => decide (p k = 0), ?_⟩
  rw [← hvp]
  have hcor : (fun k => if decide (p k = 0) then (0:ℝ) else 1) = corner p := by
    funext k; simp [corner]
  simp only [hcor, val, ← e1, ← e2]

end Problem26.S1
