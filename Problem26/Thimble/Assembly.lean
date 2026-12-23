module

public import Problem26.Thimble.Claims
public import Problem26.LayerC1

/-!
# Block S5: `ThimbleCurrent n` from the blocks S1–S4, E1 and E2

This is the proof of Theorem 12.1 of the paper. The blocks are stated in `Problem26.Thimble.Claims`
and proved in other files. Construction (the contraction determines `δ`, and the push is then chosen
for this `δ`):
1. **Cone** (`exists_cone`): from S1 (`K_D` finite) choose grid angles `α₁ < γ₁ < θ₁ < θ₂ < γ₂ < α₂`
   (rational multiples of `π`, so `e^{iθ}` is algebraic) such that the closed cone `[α₁, α₂]` misses
   `K_D ∖ {0}`. `V := openCone γ₁ γ₂` (open, connected, `0 ∉ V`, unbounded); `S₀ := sector 1 θ₁ θ₂`
   (`ρ = 1`), `closure S₀ ∖ 0 ⊆ V`.
2. **S3** for `V` gives `δ` and the cut-off contraction `G`.
3. **S2** for this `δ` (its hypothesis is S1's corollary `lowerBound_of_disjoint`) gives `Ψ`.
4. **Thimble** `P = thimble Ψ G : ℝ^{n+1} → ℂ^n`,
   `P(t, x) = G(max(t-1, 0), (1 - min(t,1)) x + min(t,1) Ψ(x))`, i.e. the straight homotopy on
   `[0,1]` followed by `G(t-1, Ψ x)` on `[1, 2)`; `F = f ∘ P`, `g = 1_{Q×[0,2)} · (-jac f P)`.
5. (a) properness over `V` (`hprop`, `havoid`) + S4's integrability; (b) S4 on `[0,T] × Q` for
   rational `T` close to `2`: the top face and the part `t ≥ T` are invisible to `X ∈ C_c^∞(V)`, the
   bottom face is `∫_Q X(f)` (`faceDet_thimble_zero`), the side faces are flat; (c) with
   `R = max(sup_{[0,1]×Q} |F|, 1)`; `F₀ = F`, `g₀ = 1_{F ∈ S₀} g` (`SA ∅` by E2), and the
   `w₀`-integrability from E1, whose mass hypothesis is (a) on the compact sets
   `{r ≤ |s| ≤ 1, θ₁ ≤ arg s ≤ θ₂} ⊆ V`.
-/

open MeasureTheory MvPolynomial Filter Topology Set
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace Problem26.Thimble

variable {n : ℕ}

/-! ## S1: the corollary -/

theorem Dfun_nonneg (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : 0 ≤ Dfun f z :=
  Real.sqrt_nonneg _

/-- **S1 corollary** (paper, Corollary 8.3): if a compact `A` misses `K_D`, then
`D ≥ c₀ > 0` on `f⁻¹(A)`. -/
theorem lowerBound_of_disjoint (f : MvPolynomial (Fin n) ℂ) {A : Set ℂ} (hA : IsCompact A)
    (hAK : ∀ c ∈ A, c ∉ KD f) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z, ev f z ∈ A → c₀ ≤ Dfun f z := by
  by_contra h
  push Not at h
  choose z hzA hzD using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨c, hcA, φ, hφ, hlim⟩ := hA.tendsto_subseq hzA
  refine hAK c hcA ⟨fun k => z (φ k), ?_, hlim⟩
  have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact squeeze_zero (fun k => Dfun_nonneg _ _) (fun k => (hzD (φ k)).le)
    (h1.comp hφ.tendsto_atTop)

/-! ## Polar coordinates, cones -/

/-- `polar (r, θ) = r e^{iθ}`. -/
def polar (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)

theorem continuous_polar : Continuous polar := by
  unfold polar; fun_prop

theorem norm_polar {r θ : ℝ} (hr : 0 ≤ r) : ‖polar (r, θ)‖ = r := by
  simp [polar, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

theorem polar_ne_zero {r θ : ℝ} (hr : 0 < r) : polar (r, θ) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)

theorem arg_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (polar (r, θ)) = θ := by
  simp only [polar]
  rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, toIocMod_eq_self]
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring]

theorem eq_polar (s : ℂ) : polar (‖s‖, Complex.arg s) = s :=
  Complex.norm_mul_exp_arg_mul_I s

theorem openCone_eq {γ₁ γ₂ : ℝ} (hγ₂ : γ₂ ≤ Real.pi) :
    openCone γ₁ γ₂ = Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo γ₁ γ₂ := by
  ext s
  simp only [openCone, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioo,
    Complex.mem_slitPlane_iff_arg]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨(h2.trans_le hγ₂).ne, h0⟩, h1, h2⟩
  · rintro ⟨⟨_, h0⟩, h1, h2⟩; exact ⟨h0, h1, h2⟩

theorem isOpen_openCone {γ₁ γ₂ : ℝ} (hγ₂ : γ₂ ≤ Real.pi) : IsOpen (openCone γ₁ γ₂) := by
  rw [openCone_eq hγ₂]
  exact ContinuousOn.isOpen_inter_preimage
    (fun s hs => (Complex.continuousAt_arg hs).continuousWithinAt) Complex.isOpen_slitPlane
    isOpen_Ioo

theorem openCone_eq_image {γ₁ γ₂ : ℝ} (h1 : -Real.pi ≤ γ₁) (h2 : γ₂ ≤ Real.pi) :
    openCone γ₁ γ₂ = polar '' (Ioi 0 ×ˢ Ioo γ₁ γ₂) := by
  ext s
  constructor
  · rintro ⟨h0, ha, hb⟩
    exact ⟨(‖s‖, Complex.arg s), ⟨norm_pos_iff.2 h0, ha, hb⟩, eq_polar s⟩
  · rintro ⟨⟨r, θ⟩, ⟨hr, ha, hb⟩, rfl⟩
    have hθ : θ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    exact ⟨polar_ne_zero hr, by rw [arg_polar hr hθ]; exact ha, by rw [arg_polar hr hθ]; exact hb⟩

theorem isPreconnected_openCone {γ₁ γ₂ : ℝ} (h1 : -Real.pi ≤ γ₁) (h2 : γ₂ ≤ Real.pi) :
    IsPreconnected (openCone γ₁ γ₂) := by
  rw [openCone_eq_image h1 h2]
  exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ continuous_polar.continuousOn

theorem measurableSet_sector (ρ θ₁ θ₂ : ℝ) : MeasurableSet (sector ρ θ₁ θ₂) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    ((measurableSet_lt measurable_norm measurable_const).inter
      ((measurableSet_lt measurable_const Complex.measurable_arg).inter
        (measurableSet_lt Complex.measurable_arg measurable_const)))

/-! ## Grid angles and the choice of the cone -/

/-- Grid angle `π (j/L - 1) ∈ [-π, π]`. -/
def ang (L j : ℕ) : ℝ := Real.pi * ((j : ℝ) / L - 1)

theorem ang_lt_ang {L j j' : ℕ} (hL : 0 < L) (h : j < j') : ang L j < ang L j' := by
  unfold ang
  have : (j : ℝ) / L < (j' : ℝ) / L :=
    div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast hL)
  exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos

theorem neg_pi_lt_ang {L j : ℕ} (hL : 0 < L) (hj : 0 < j) : -Real.pi < ang L j := by
  unfold ang
  have : (0 : ℝ) < (j : ℝ) / L := div_pos (by exact_mod_cast hj) (by exact_mod_cast hL)
  nlinarith [Real.pi_pos]

theorem ang_lt_pi {L j : ℕ} (hL : 0 < L) (hj : j < 2 * L) : ang L j < Real.pi := by
  unfold ang
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have : (j : ℝ) / L < 2 := by
    rw [div_lt_iff₀ hL']; exact_mod_cast (by omega : j < 2 * L)
  nlinarith [Real.pi_pos]

theorem exp_ang_mem (L j : ℕ) (hL : 0 < L) :
    Complex.exp ((ang L j : ℝ) * Complex.I) ∈ KZ.Qbar := by
  rw [mem_algebraicClosure_iff]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hpow : Complex.exp ((ang L j : ℝ) * Complex.I) ^ (2 * L) = 1 := by
    rw [← Complex.exp_nat_mul]
    have : ((2 * L : ℕ) : ℂ) * ((ang L j : ℝ) * Complex.I)
        = (((j : ℤ) - L : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold ang; push_cast; field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨Polynomial.X ^ (2 * L) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1, ?_⟩
  simp [hpow]

/-- **Choice of the cone**: the first step of the construction. -/
theorem exists_cone (B : Set ℂ) (hB : B.Finite) :
    ∃ α₁ γ₁ θ₁ θ₂ γ₂ α₂ : ℝ, -Real.pi < α₁ ∧ α₁ < γ₁ ∧ γ₁ < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < γ₂ ∧
      γ₂ < α₂ ∧ α₂ < Real.pi ∧ θ₂ - θ₁ < Real.pi ∧
      Complex.exp (γ₁ * Complex.I) ∈ KZ.Qbar ∧ Complex.exp (γ₂ * Complex.I) ∈ KZ.Qbar ∧
      Complex.exp (θ₁ * Complex.I) ∈ KZ.Qbar ∧ Complex.exp (θ₂ * Complex.I) ∈ KZ.Qbar ∧
      ∀ b ∈ B, b ≠ 0 → Complex.arg b ∉ Icc α₁ α₂ := by
  classical
  set m := hB.toFinset.card with hm
  set L := 3 * (m + 2) with hLdef
  have hL : 0 < L := by omega
  have key : ∃ k ∈ Finset.range (m + 1), ∀ b ∈ B, b ≠ 0 →
      Complex.arg b ∉ Icc (ang L (6 * k + 1)) (ang L (6 * k + 6)) := by
    by_contra hcon
    push Not at hcon
    choose! w hwB hw0 hwI using hcon
    obtain ⟨k, hk, k', hk', hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (m + 1))
        (t := hB.toFinset) (by rw [Finset.card_range]; omega) (f := w)
        (fun k hk => hB.mem_toFinset.2 (hwB k hk))
    have h1 := hwI k hk
    have h2 := hwI k' hk'
    rw [heq] at h1
    rcases lt_or_gt_of_ne hne with h | h
    · have : ang L (6 * k + 6) < ang L (6 * k' + 1) := ang_lt_ang hL (by omega)
      linarith [h1.2, h2.1]
    · have : ang L (6 * k' + 6) < ang L (6 * k + 1) := ang_lt_ang hL (by omega)
      linarith [h1.1, h2.2]
  obtain ⟨k, hk, hkB⟩ := key
  have hk' : k < m + 1 := Finset.mem_range.1 hk
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hdiff : ang L (6 * k + 4) - ang L (6 * k + 3) = Real.pi / L := by
    unfold ang; push_cast; field_simp; ring
  refine ⟨ang L (6 * k + 1), ang L (6 * k + 2), ang L (6 * k + 3), ang L (6 * k + 4),
    ang L (6 * k + 5), ang L (6 * k + 6), neg_pi_lt_ang hL (by omega), ang_lt_ang hL (by omega),
    ang_lt_ang hL (by omega), ang_lt_ang hL (by omega), ang_lt_ang hL (by omega),
    ang_lt_ang hL (by omega), ang_lt_pi hL (by omega), ?_, exp_ang_mem _ _ hL,
    exp_ang_mem _ _ hL, exp_ang_mem _ _ hL, exp_ang_mem _ _ hL, hkB⟩
  rw [hdiff]
  exact div_lt_self Real.pi_pos (by linarith)

/-! ## Boxes and the domain `Q × [0,2)` -/

/-- The parameter domain `Q × [0,2) ⊆ ℝ^{n+1}` of the thimble. -/
def domain (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {u | 0 ≤ u 0 ∧ u 0 < 2 ∧ ∀ j : Fin n, 0 ≤ u j.succ ∧ u j.succ ≤ 1}

theorem cube_iff {x : Fin n → ℝ} : x ∈ cube n ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
  simp [cube, Set.mem_Icc, Pi.le_def, forall_and]

theorem tail_mem_cube (u : Fin (n + 1) → ℝ) :
    Fin.tail u ∈ cube n ↔ ∀ j : Fin n, 0 ≤ u j.succ ∧ u j.succ ≤ 1 :=
  cube_iff

theorem mem_box {T : ℝ} {u : Fin (n + 1) → ℝ} :
    u ∈ box n T ↔ 0 ≤ u 0 ∧ u 0 ≤ T ∧ ∀ j : Fin n, 0 ≤ u j.succ ∧ u j.succ ≤ 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0 0, by simpa using h1 0, fun j => ⟨h0 j.succ, by simpa using h1 j.succ⟩⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using a
      · simpa using (c j).1
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using b
      · simpa using (c j).2

theorem box_subset_domain {T : ℝ} (hT : T < 2) : box n T ⊆ domain n := fun _ hu =>
  ⟨(mem_box.1 hu).1, (mem_box.1 hu).2.1.trans_lt hT, (mem_box.1 hu).2.2⟩

theorem cons_mem_domain {t : ℝ} {x : Fin n → ℝ} (h0 : 0 ≤ t) (h2 : t < 2) (hx : x ∈ cube n) :
    (Fin.cons t x : Fin (n + 1) → ℝ) ∈ domain n :=
  ⟨by simpa using h0, by simpa using h2, fun j => by simpa using cube_iff.1 hx j⟩

theorem cons_mem_box {t : ℝ} {x : Fin n → ℝ} (h0 : 0 ≤ t) (hx : x ∈ cube n) :
    (Fin.cons t x : Fin (n + 1) → ℝ) ∈ box n t :=
  mem_box.2 ⟨by simpa using h0, by simp, fun j => by simpa using cube_iff.1 hx j⟩

theorem measurableSet_domain : MeasurableSet (domain n) := by
  have : domain n = {u : Fin (n + 1) → ℝ | 0 ≤ u 0} ∩ {u | u 0 < 2} ∩
      ⋂ j : Fin n, ({u : Fin (n + 1) → ℝ | 0 ≤ u j.succ} ∩ {u | u j.succ ≤ 1}) := by
    ext u; simp [domain, and_assoc]
  rw [this]
  refine ((measurableSet_le measurable_const (measurable_pi_apply 0)).inter
    (measurableSet_lt (measurable_pi_apply 0) measurable_const)).inter
    (MeasurableSet.iInter fun j => ?_)
  exact (measurableSet_le measurable_const (measurable_pi_apply _)).inter
    (measurableSet_le (measurable_pi_apply _) measurable_const)

/-! ## The thimble map -/

section thimble

variable (Ψ : (Fin n → ℝ) → (Fin n → ℂ)) (G : ℝ × (Fin n → ℂ) → (Fin n → ℂ))

/-- The straight homotopy from `Q` to `Ψ(Q)`, frozen at `t = 1` for `t ≥ 1`. -/
def strH (u : Fin (n + 1) → ℝ) : Fin n → ℂ := fun j =>
  ((1 - min (u 0) 1 : ℝ) : ℂ) * (u j.succ : ℂ) + ((min (u 0) 1 : ℝ) : ℂ) * Ψ (Fin.tail u) j

/-- The thimble `P : Q × [0,2) → ℂ^n`, a single continuous `SA ∅` map (paper, (12.1)):
`P(t, x) = G(max(t-1,0), strH(t,x))`. -/
def thimble (u : Fin (n + 1) → ℝ) : Fin n → ℂ := G (max (u 0 - 1) 0, strH Ψ u)

theorem continuousOn_thimble (hΨ : ContinuousOn Ψ (cube n))
    (hG : ContinuousOn G (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ)) :
    ContinuousOn (thimble Ψ G) (domain n) := by
  have hmaps : MapsTo (fun u : Fin (n + 1) → ℝ => (max (u 0 - 1) 0, strH Ψ u)) (domain n)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ) := by
    intro u hu
    exact ⟨⟨le_max_right _ _, max_lt (by linarith [hu.2.1]) one_pos⟩, trivial⟩
  have htail : ContinuousOn (fun u : Fin (n + 1) → ℝ => Ψ (Fin.tail u)) (domain n) :=
    hΨ.comp (continuous_pi fun j => continuous_apply _).continuousOn
      (fun u hu => (tail_mem_cube u).2 hu.2.2)
  have hstr : ContinuousOn (strH Ψ) (domain n) := by
    refine continuousOn_pi.2 fun j => ?_
    have hj : ContinuousOn (fun u : Fin (n + 1) → ℝ => Ψ (Fin.tail u) j) (domain n) :=
      (continuous_apply j).comp_continuousOn htail
    have c1 : Continuous fun u : Fin (n + 1) → ℝ =>
        ((1 - min (u 0) 1 : ℝ) : ℂ) * ((u j.succ : ℝ) : ℂ) := by fun_prop
    have c2 : Continuous fun u : Fin (n + 1) → ℝ => ((min (u 0) 1 : ℝ) : ℂ) := by fun_prop
    exact c1.continuousOn.add (c2.continuousOn.mul hj)
  have hc : Continuous fun u : Fin (n + 1) → ℝ => max (u 0 - 1) 0 := by fun_prop
  exact hG.comp (hc.continuousOn.prodMk hstr) hmaps

theorem thimble_flat
    (hΨf : ∀ x ∈ cube n, ∀ j, (x j = 0 ∨ x j = 1) → Ψ x j = (x j : ℂ))
    (hGf : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ z j, (z j = 0 ∨ z j = 1) → G (s, z) j = z j)
    {u : Fin (n + 1) → ℝ} (hu : u ∈ domain n) (j : Fin n) (hj : u j.succ = 0 ∨ u j.succ = 1) :
    thimble Ψ G u j = (u j.succ : ℂ) := by
  have hs : strH Ψ u j = (u j.succ : ℂ) := by
    simp only [strH]
    rw [hΨf (Fin.tail u) ((tail_mem_cube u).2 hu.2.2) j hj]
    simp only [Fin.tail]
    push_cast; ring
  simp only [thimble]
  rw [hGf _ ⟨le_max_right _ _, max_lt (by linarith [hu.2.1]) one_pos⟩ _ j
    (by rw [hs]; rcases hj with h | h <;> simp [h]), hs]

theorem thimble_zero (hG0 : ∀ z, G (0, z) = z) (x : Fin n → ℝ) :
    thimble Ψ G (Fin.cons 0 x) = emb x := by
  funext j
  simp [thimble, strH, hG0, emb]

theorem thimble_of_one_le {u : Fin (n + 1) → ℝ} (hu : 1 ≤ u 0) :
    thimble Ψ G u = G (u 0 - 1, Ψ (Fin.tail u)) := by
  unfold thimble
  rw [max_eq_left (by linarith)]
  congr 2
  funext j
  simp [strH, min_eq_right hu]

theorem thimble_one (hG0 : ∀ z, G (0, z) = z) (x : Fin n → ℝ) :
    thimble Ψ G (Fin.cons 1 x) = Ψ x := by
  rw [thimble_of_one_le Ψ G (by simp)]
  simp [hG0]

theorem measurable_thimble (hΨ : Measurable Ψ) (hG : Measurable G) :
    Measurable (thimble Ψ G) := by
  have htail : Measurable fun u : Fin (n + 1) → ℝ => Ψ (Fin.tail u) :=
    hΨ.comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
  have hstr : Measurable (strH Ψ) := by
    refine measurable_pi_iff.2 fun j => ?_
    have hj : Measurable fun u : Fin (n + 1) → ℝ => Ψ (Fin.tail u) j :=
      (measurable_pi_apply j).comp htail
    have c1 : Measurable fun u : Fin (n + 1) → ℝ =>
        ((1 - min (u 0) 1 : ℝ) : ℂ) * ((u j.succ : ℝ) : ℂ) := by fun_prop
    have c2 : Measurable fun u : Fin (n + 1) → ℝ => ((min (u 0) 1 : ℝ) : ℂ) := by fun_prop
    exact c1.add (c2.mul hj)
  have hc : Measurable fun u : Fin (n + 1) → ℝ => max (u 0 - 1) 0 := by fun_prop
  exact hG.comp (hc.prodMk hstr)

theorem sa_thimble (hΨ : Geo.SA ∅ Ψ) (hG : Geo.SA ∅ G) : Geo.SA ∅ (thimble Ψ G) := by
  unfold thimble strH Fin.tail
  sadef

/-- The bottom face of the thimble is the identity of `Q`, so its face Jacobian is `1`. -/
theorem faceDet_thimble_zero (hG0 : ∀ z, G (0, z) = z) (x : Fin n → ℝ) :
    faceDet (thimble Ψ G) 0 x = 1 := by
  unfold faceDet
  have hfun : ∀ j : Fin n, (fun y : Fin n → ℝ => thimble Ψ G (Fin.cons 0 y) j)
      = fun y => ((y j : ℝ) : ℂ) := fun j => funext fun y => by
    rw [thimble_zero Ψ G hG0]; rfl
  have hd : ∀ j k : Fin n, fderiv ℝ (fun y : Fin n → ℝ => ((y j : ℝ) : ℂ)) x (Pi.single k 1)
      = if j = k then 1 else 0 := by
    intro j k
    rw [show (fun y : Fin n → ℝ => ((y j : ℝ) : ℂ)) = ⇑(Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) from rfl,
      ContinuousLinearMap.fderiv]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Pi.single_apply, hjk]
  convert Matrix.det_one (n := Fin n) (R := ℂ) using 2
  ext j k
  rw [Matrix.of_apply, hfun j, hd j k, Matrix.one_apply]

end thimble

theorem measurable_jac (f : MvPolynomial (Fin n) ℂ) (P : (Fin (n + 1) → ℝ) → (Fin n → ℂ)) :
    Measurable (jac f P) := by
  have hent : ∀ a k : Fin (n + 1), Measurable fun u =>
      (Fin.cases (fderiv ℝ (fun w => (starRingEnd ℂ) (ev f (P w))) u)
        (fun j => fderiv ℝ (fun w => P w j) u) a : (Fin (n + 1) → ℝ) →L[ℝ] ℂ)
        (Pi.single k 1) := by
    intro a k
    induction a using Fin.cases with
    | zero => simpa using measurable_fderiv_apply_const ℝ _ (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ)
    | succ j => simpa using measurable_fderiv_apply_const ℝ _ (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ)
  unfold jac
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hent (σ i) i).const_mul _

theorem dbar_eq_zero_of_notMem {X : ℂ → ℂ} {s : ℂ} (hs : s ∉ tsupport X) : dbar X s = 0 := by
  have h : X =ᶠ[𝓝 s] (0 : ℂ → ℂ) := notMem_tsupport_iff_eventuallyEq.1 hs
  have : fderiv ℝ X s = 0 := by
    rw [h.fderiv_eq, show (0 : ℂ → ℂ) = fun _ => (0 : ℂ) from rfl, fderiv_const_apply]
  simp [dbar, this]

/-! ## Block S5: the assembly -/

/-- **Block S5**: `ThimbleCurrent n` from the blocks S1–S4, E1 (`TameMass`) and E2 (`SACalculus`)
(paper, proof of Theorem 12.1). -/
theorem thimbleCurrent_of_blocks (h1 : S1Finite n) (h2 : S2Push n) (h3 : S3Contract n)
    (h4 : S4Stokes n) (hE1 : TameMass) (hE2 : SACalculus n) : ThimbleCurrent n := by
  intro f hqf _
  -- 1. the cone
  obtain ⟨α₁, γ₁, θ₁, θ₂, γ₂, α₂, hα₁, hαγ, hγθ, hθθ, hθγ, hγα, hα₂, hθπ, hqγ₁, hqγ₂, hqθ₁,
    hqθ₂, hKD⟩ := exists_cone (KD f) (h1 f hqf)
  -- 2. triangulation, `δ` and the contraction (S3)
  obtain ⟨δ, hδ, G, hGsa, hGm, hGc, hG0, hGf, hGV, hGconv, hGbd⟩ :=
    h3 f hqf γ₁ γ₂ (by linarith) (by linarith) (by linarith) hqγ₁ hqγ₂
  -- 3. the push (S2), its hypothesis from S1's corollary
  obtain ⟨Ψ, hΨsa, hΨm, hΨc, hΨf, hΨpush⟩ := h2 f hqf α₁ γ₁ γ₂ α₂ hα₁ hαγ (by linarith) hγα
    hα₂.le (fun A hA hAc => lowerBound_of_disjoint f hA fun c hcA hcK =>
      hKD c hcK (hAc hcA).1 ⟨(hAc hcA).2.1, (hAc hcA).2.2⟩) δ hδ
  -- 4. the thimble
  set P := thimble Ψ G with hPdef
  set F : (Fin (n + 1) → ℝ) → ℂ := fun u => ev f (P u) with hFdef
  set g : (Fin (n + 1) → ℝ) → ℂ := (domain n).indicator (fun u => -jac f P u) with hgdef
  have hPc : ContinuousOn P (domain n) := continuousOn_thimble Ψ G hΨc hGc
  have hPsa : Geo.SA ∅ P := sa_thimble Ψ G hΨsa hGsa
  have hPm : Measurable P := measurable_thimble Ψ G hΨm hGm
  have hev : Continuous fun z : Fin n → ℂ => ev f z := MvPolynomial.continuous_eval f
  have hFm : Measurable F := hev.measurable.comp hPm
  have hgm : Measurable g := (measurable_jac f P).neg.indicator measurableSet_domain
  set V := openCone γ₁ γ₂ with hVdef
  -- properness over `V` (uniform escape, (12.2) in the paper)
  have hprop : ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, T₀ < 2 ∧
      ∀ u ∈ domain n, T₀ ≤ u 0 → F u ∈ V → ‖F u‖ < ε := by
    intro ε hε
    obtain ⟨s₀, hs₀, hconv⟩ := hGconv ε hε
    refine ⟨1 + max s₀ 0, by linarith [max_lt hs₀ one_pos], fun u hu hT hFV => ?_⟩
    have h1u : 1 ≤ u 0 := by linarith [le_max_right s₀ 0]
    have hx : Fin.tail u ∈ cube n := (tail_mem_cube u).2 hu.2.2
    have hPu : P u = G (u 0 - 1, Ψ (Fin.tail u)) := thimble_of_one_le Ψ G h1u
    have hsI : u 0 - 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.2.1]⟩
    have hFV' : ev f (G (u 0 - 1, Ψ (Fin.tail u))) ∈ V := by rw [← hPu]; exact hFV
    have hsmall := hΨpush _ hx (hGV _ hsI _ hFV')
    have := hconv (u 0 - 1) ⟨by linarith [le_max_left s₀ 0], hsI.2⟩ _ hsmall
    show ‖ev f (P u)‖ < ε
    rw [hPu]; exact this
  have havoid : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∃ T₀ : ℝ, T₀ < 2 ∧
      ∀ u ∈ domain n, T₀ ≤ u 0 → F u ∉ K := by
    intro K hK hKV
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, two_pos, fun u _ _ h => by rw [hKe] at h; exact h⟩
    obtain ⟨s₁, hs₁K, hs₁min⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
    have hε : 0 < ‖s₁‖ := norm_pos_iff.2 (hKV hs₁K).1
    obtain ⟨T₀, hT₀, hT⟩ := hprop _ hε
    refine ⟨T₀, hT₀, fun u hu hTu hFK => ?_⟩
    have hle : ‖s₁‖ ≤ ‖F u‖ := hs₁min hFK
    exact absurd hle (not_le.2 (hT u hu hTu (hKV hFK)))
  have hrat : ∀ T₀ : ℝ, T₀ < 2 → ∃ q : ℚ, 0 < q ∧ T₀ < q ∧ (q : ℝ) < 2 := by
    intro T₀ hT₀
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hT₀ two_pos)
    exact ⟨q, by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hq1),
      lt_of_le_of_lt (le_max_left _ _) hq1, hq2⟩
  have hS4 := fun (q : ℚ) (hq0 : 0 < q) (hq2 : (q : ℝ) < 2) =>
    h4 f hqf q P hq0 hPsa (hPc.mono (box_subset_domain hq2))
      (fun u hu j hj => thimble_flat Ψ G hΨf hGf (box_subset_domain hq2 hu) j hj)
  -- the radius `R`
  have hb1 : box n 1 ⊆ domain n := box_subset_domain (by norm_num)
  have hcpt : IsCompact (box n 1) := isCompact_Icc
  obtain ⟨R₁, hR₁⟩ := hcpt.exists_bound_of_continuousOn (hev.comp_continuousOn (hPc.mono hb1))
  set R := max R₁ 1 with hRdef
  have hFbd : ∀ u ∈ domain n, ‖F u‖ ≤ R := by
    intro u hu
    rcases le_or_gt (u 0) 1 with h | h
    · exact (hR₁ u (mem_box.2 ⟨hu.1, h, hu.2.2⟩)).trans (le_max_left _ _)
    · have hPu : P u = G (u 0 - 1, Ψ (Fin.tail u)) := thimble_of_one_le Ψ G h.le
      have hx : Fin.tail u ∈ cube n := (tail_mem_cube u).2 hu.2.2
      have h1x : P (Fin.cons 1 (Fin.tail u)) = Ψ (Fin.tail u) := thimble_one Ψ G hG0 _
      have hΨb : ‖ev f (Ψ (Fin.tail u))‖ ≤ R₁ := by
        have := hR₁ _ (cons_mem_box zero_le_one hx)
        rwa [Function.comp_apply, h1x] at this
      calc ‖F u‖ = ‖ev f (G (u 0 - 1, Ψ (Fin.tail u)))‖ := by
            rw [show F u = ev f (P u) from rfl, hPu]
        _ ≤ max ‖ev f (Ψ (Fin.tail u))‖ 1 := hGbd _ ⟨by linarith, by linarith [hu.2.1]⟩ _
        _ ≤ R := max_le_max hΨb le_rfl
  have hR1 : 1 ≤ R := le_max_right _ _
  have hsup : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1,
      ‖MvPolynomial.eval (fun i => (x i : ℂ)) f‖ ≤ R := by
    intro x hx
    have := hFbd _ (cons_mem_domain le_rfl two_pos hx)
    rwa [show F (Fin.cons 0 x) = ev f (emb x) by
      rw [show F (Fin.cons 0 x) = ev f (P (Fin.cons 0 x)) from rfl, hPdef,
        thimble_zero Ψ G hG0]] at this
  have hfar : ∃ s ∈ V, R < ‖s‖ := by
    have hθ : (γ₁ + γ₂) / 2 ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    have hr : (0 : ℝ) < R + 1 := by linarith
    refine ⟨polar (R + 1, (γ₁ + γ₂) / 2), ⟨polar_ne_zero hr, ?_, ?_⟩, ?_⟩
    · rw [arg_polar hr hθ]; linarith
    · rw [arg_polar hr hθ]; linarith
    · rw [norm_polar hr.le]; linarith
  -- (a)
  have ha : ∀ K, IsCompact K → K ⊆ V → IntegrableOn g (F ⁻¹' K) := by
    intro K hK hKV
    obtain ⟨T₀, hT₀, hT⟩ := havoid K hK hKV
    obtain ⟨q, hq0, hqT, hq2⟩ := hrat T₀ hT₀
    have hint := (hS4 q hq0 hq2).1
    rw [hgdef, IntegrableOn, integrable_indicator_iff measurableSet_domain, IntegrableOn,
      Measure.restrict_restrict measurableSet_domain]
    refine hint.neg.mono_set fun u hu => ?_
    obtain ⟨hud, huK⟩ := hu
    refine mem_box.2 ⟨hud.1, ?_, hud.2.2⟩
    by_contra hlt
    push Not at hlt
    exact hT u hud (by linarith) huK
  -- (b)
  have hb : ∀ X : ℂ → ℂ, IsTestFn V X → ∫ u, dbar X (F u) * g u
      = ∫ x in Set.Icc (0 : Fin n → ℝ) 1, X (MvPolynomial.eval (fun i => (x i : ℂ)) f) := by
    rintro X ⟨hXs, hXc, hXV⟩
    obtain ⟨T₀, hT₀, hT⟩ := havoid (tsupport X) hXc hXV
    obtain ⟨q, hq0, hqT, hq2⟩ := hrat T₀ hT₀
    have hS := (hS4 q hq0 hq2).2 X hXs hXc
    have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
    have e1 : ∫ u, dbar X (F u) * g u = ∫ u in domain n, dbar X (F u) * -jac f P u := by
      rw [← integral_indicator measurableSet_domain]
      congr 1; funext u
      by_cases hu : u ∈ domain n <;> simp [hgdef, hu]
    have e2 : ∫ u in domain n, dbar X (F u) * -jac f P u
        = ∫ u in box n q, dbar X (F u) * -jac f P u := by
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_domain
        (box_subset_domain hq2) fun u hu => ?_
      obtain ⟨hud, hub⟩ := hu
      have hqu : (q : ℝ) < u 0 := by
        by_contra hle
        push Not at hle
        exact hub (mem_box.2 ⟨hud.1, hle, hud.2.2⟩)
      rw [dbar_eq_zero_of_notMem (hT u hud (by linarith)), zero_mul]
    have e3 : ∫ x in cube n, X (ev f (P (Fin.cons (q : ℝ) x))) * faceDet P q x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hmem := cons_mem_domain (t := (q : ℝ)) hq0'.le hq2 hx
      rw [image_eq_zero_of_notMem_tsupport (hT _ hmem (by simpa using hqT.le)), zero_mul]
    have e4 : ∫ x in cube n, X (ev f (P (Fin.cons 0 x))) * faceDet P 0 x
        = ∫ x in cube n, X (ev f (emb x)) := by
      congr 1; funext x
      rw [hPdef, thimble_zero Ψ G hG0, faceDet_thimble_zero Ψ G hG0, mul_one]
    show _ = ∫ x in cube n, X (ev f (emb x))
    rw [e1, e2]
    calc ∫ u in box n q, dbar X (F u) * -jac f P u
        = -(∫ u in box n q, dbar X (ev f (P u)) * jac f P u) := by
          rw [← integral_neg]; congr 1; funext u; ring
      _ = ∫ x in cube n, X (ev f (emb x)) := by rw [hS, e3, e4]; ring
  -- (c)
  have hc : ∀ᵐ u, R < ‖F u‖ → g u = 0 := by
    refine ae_of_all _ fun u hRu => ?_
    by_cases hu : u ∈ domain n
    · exact absurd (hFbd u hu) (not_le.2 hRu)
    · simp [hgdef, Set.indicator_of_notMem hu]
  -- the `SA ∅` representatives on `F⁻¹(S₀)` and the `w₀`-integrability
  have hsecm : MeasurableSet (sector 1 θ₁ θ₂) := measurableSet_sector _ _ _
  have hSm : MeasurableSet (F ⁻¹' sector 1 θ₁ θ₂) := hFm hsecm
  have hg₀m : Measurable ((F ⁻¹' sector 1 θ₁ θ₂).indicator g) := hgm.indicator hSm
  obtain ⟨hFsa, hJsa⟩ := hE2.1 f hqf P hPsa
  have hsecsa := hE2.2 θ₁ θ₂ (by linarith) hθθ (by linarith) hqθ₁ hqθ₂
  have hdomsa : Geo.SA ∅ (fun u : Fin (n + 1) → ℝ => u ∈ domain n) := by
    simp only [domain, mem_setOf_eq]
    sadef
  have hg₀sa : Geo.SA ∅ ((F ⁻¹' sector 1 θ₁ θ₂).indicator g) := by
    classical
    have : Geo.SA ∅ (fun u => if ev f (P u) ∈ sector 1 θ₁ θ₂ then
        (if u ∈ domain n then -jac f P u else 0) else 0) := by
      sadef
    refine this.congr fun u => ?_
    simp only [hgdef, Set.indicator_apply, mem_preimage, hFdef]
  have hbnd : ∀ u, (F ⁻¹' sector 1 θ₁ θ₂).indicator g u ≠ 0 → ‖F u‖ ≤ 1 := by
    intro u hu
    by_cases hS : u ∈ F ⁻¹' sector 1 θ₁ θ₂
    · exact hS.2.1.le
    · exact absurd (Set.indicator_of_notMem hS _) hu
  have hmass : ∀ r : ℝ, 0 < r →
      IntegrableOn ((F ⁻¹' sector 1 θ₁ θ₂).indicator g) {u | r ≤ ‖F u‖} := by
    intro r hr
    have hKr : IsCompact (polar '' (Icc r 1 ×ˢ Icc θ₁ θ₂)) :=
      (isCompact_Icc.prod isCompact_Icc).image continuous_polar
    have hKrV : polar '' (Icc r 1 ×ˢ Icc θ₁ θ₂) ⊆ V := by
      rintro _ ⟨⟨ρ', θ⟩, ⟨⟨hρ1, _⟩, hθ1, hθ2⟩, rfl⟩
      have hρ : 0 < ρ' := hr.trans_le hρ1
      have hθ : θ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
      exact ⟨polar_ne_zero hρ, by rw [arg_polar hρ hθ]; linarith,
        by rw [arg_polar hρ hθ]; linarith⟩
    have hgK := ha _ hKr hKrV
    rw [IntegrableOn, integrable_indicator_iff hSm, IntegrableOn, Measure.restrict_restrict hSm]
    refine hgK.mono_set fun u hu => ?_
    obtain ⟨huS, hur⟩ := hu
    exact ⟨(‖F u‖, Complex.arg (F u)), ⟨⟨hur, huS.2.1.le⟩, huS.2.2.1.le, huS.2.2.2.le⟩,
      eq_polar _⟩
  obtain ⟨w₀, hw₀, hint⟩ := hE1 (n + 1) F ((F ⁻¹' sector 1 θ₁ θ₂).indicator g) 1 hFsa hg₀sa
    hFm hg₀m hbnd hmass
  refine ⟨1, θ₁, θ₂, ⟨one_pos, by linarith, hθθ, by linarith, hθπ, hqθ₁, hqθ₂⟩, V, R,
    isOpen_openCone (by linarith), isPreconnected_openCone (by linarith) (by linarith),
    fun h => h.1 rfl, fun s hs => ⟨norm_pos_iff.1 hs.1, by linarith [hs.2.2.1],
      by linarith [hs.2.2.2]⟩, hsup, hfar, n + 1, F, g, hFm, hgm, ha, hb, hc, F,
    (F ⁻¹' sector 1 θ₁ θ₂).indicator g, w₀, hw₀, hFsa, hg₀sa, hFm, hg₀m,
    fun u hu => ⟨rfl, Set.indicator_of_mem (show u ∈ F ⁻¹' sector 1 θ₁ θ₂ from hu) g⟩,
    fun u hu => Set.indicator_of_notMem (show u ∉ F ⁻¹' sector 1 θ₁ θ₂ from hu) g, hint⟩

/-- Layer C1 applied: `SectorRep n` from the blocks. Not used in the main proof. -/
theorem sectorRep_of_blocks (h1 : S1Finite n) (h2 : S2Push n) (h3 : S3Contract n)
    (h4 : S4Stokes n) (hE1 : TameMass) (hE2 : SACalculus n) : SectorRep n :=
  LayerC1.sectorRep_of_thimbleCurrent (thimbleCurrent_of_blocks h1 h2 h3 h4 hE1 hE2)

end Problem26.Thimble

end
