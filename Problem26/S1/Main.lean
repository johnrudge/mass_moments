module

public import Problem26.S1.OneChart
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cert
public import OAI.NumberTheory.Transcendence.Eff.DNF
public import OAI.NumberTheory.Transcendence.Eff.QE

/-!
# S1: the finiteness lemma (paper, Theorem 8.2 and Corollary 8.3)

S1 is the first block in the construction of the thimble current (`Problem26.Thimble.Claims`).
Everything here is for an abstract `F` with given partial derivatives; `Problem26.S1.Poly`
specialises it to polynomials.

`F : ℂ^n → ℂ` holomorphic with partial derivatives `G j` (`HasPartials F G`), `F` and all `G j`
semialgebraic over `∅` (as functions `ℂ^n → ℂ`, i.e. on `ℝ^{2n}` via real and imaginary parts),
`D = Dfun G`, `D(z)² = Σ_j min(|z_j|, |1-z_j|)² |G_j z|²`.

* `KD F G = {c | ∃ z_k, D(z_k) → 0, F(z_k) → c}`.
* `kd_finite`: `KD F G` is finite.
* `lower_bound`: for compact `A ⊂ ℂ` disjoint from `KD F G` there is `c₀ > 0` with `D z ≥ c₀`
  whenever `F z ∈ A`.

Proof of `kd_finite`: `Rect.complete` on `ℝ^{2n}` (through `wide : box → ℝ^{2n}`) applied to the
`3n + 3` SA functions `Re z_j`, `Re z_j - 1`, `Im z_j`, `tame D`, `Re bnd F`, `Im bnd F`; on each
chart the one-chart lemma `chart_finite` gives a finite set `T_i`; a point `c ∉ ⋃ T_i` has a
neighbourhood size `η_i` excluded in each chart; density of the chart images and continuity of
`D`, `F` then exclude `c` from `KD`.
-/

@[expose] public section
noncomputable section

namespace Problem26.S1

open OAI.NumberTheory.Transcendence Rect Set Filter Topology Geo

/-- Quantifier elimination (proved in OAI). -/
instance instQE : Geo.SA.QE := @Effective.DNF.assemblyStepQE (@Effective.EffQE.assemblyStep)

variable {n : ℕ}

/-- The weighted asymptotic critical values (paper, Definition 8.1). -/
def KD (F : (Fin n → ℂ) → ℂ) (G : Fin n → (Fin n → ℂ) → ℂ) : Set ℂ :=
  {c | ∃ z : ℕ → Fin n → ℂ, Tendsto (fun k => Dfun G (z k)) atTop (𝓝 0) ∧
    Tendsto (fun k => F (z k)) atTop (𝓝 c)}

/-- `D` is bounded below on `F⁻¹(A)` if `A` is compact and disjoint from `KD F G` (paper,
Corollary 8.3). -/
theorem lower_bound (F : (Fin n → ℂ) → ℂ) (G : Fin n → (Fin n → ℂ) → ℂ) {A : Set ℂ}
    (hA : IsCompact A) (hAK : Disjoint A (KD F G)) :
    ∃ c₀ > 0, ∀ z, F z ∈ A → c₀ ≤ Dfun G z := by
  by_contra hc
  push Not at hc
  choose z hzA hzD using fun k : ℕ => hc (1 / ((k:ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨c, hcA, ψ, hψ, hlim⟩ := hA.tendsto_subseq hzA
  have hD : Tendsto (fun k => Dfun G (z k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => Dfun_nonneg G _) (fun k => (hzD k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact hAK.notMem_of_mem_left hcA ⟨z ∘ ψ, hD.comp hψ.tendsto_atTop, hlim⟩

/-- `ℝ^{2n} → ℂ^n`. -/
def Zc (x : BoxSpace (n + n)) : Fin n → ℂ := fun j => ⟨x (Fin.castAdd n j), x (Fin.natAdd n j)⟩

lemma sa_Zc : SA ∅ (Zc (n := n)) := by
  unfold Zc
  sadef

lemma Zc_eq (x : BoxSpace (n + n)) (j : Fin n) :
    Zc x j = (x (Fin.castAdd n j) : ℂ) + (x (Fin.natAdd n j) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Zc]

lemma continuous_Zc : Continuous (Zc (n := n)) := by
  refine continuous_pi fun j => ?_
  simp only [Zc_eq]
  fun_prop

lemma Zc_surj (z : Fin n → ℂ) : ∃ x, Zc x = z :=
  ⟨Fin.append (fun j => (z j).re) (fun j => (z j).im), funext fun j => by
    apply Complex.ext
    · exact Fin.append_left (fun j => (z j).re) (fun j => (z j).im) j
    · exact Fin.append_right (fun j => (z j).re) (fun j => (z j).im) j⟩

lemma continuous_Dfun {G : Fin n → (Fin n → ℂ) → ℂ} (hG : ∀ j, Continuous (G j)) :
    Continuous (Dfun G) := by
  unfold Dfun mw
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => ?_)
  exact (((continuous_apply j).norm.min (continuous_const.sub (continuous_apply j)).norm).mul
    (hG j).norm).pow 2

lemma sa_Dfun {G : Fin n → (Fin n → ℂ) → ℂ} (hG : ∀ j, SA ∅ (G j)) : SA ∅ (Dfun G) := by
  unfold Dfun mw
  have := hG
  sadef

lemma sa_bnd : SA ∅ bnd := by
  unfold bnd
  sadef

lemma sa_tame : SA ∅ tame := by
  unfold tame
  sadef

/-- Index set of the functions to prepare. -/
inductive Idx (n : ℕ)
  | re (j : Fin n)
  | re1 (j : Fin n)
  | im (j : Fin n)
  | D
  | P
  | Q

instance : Finite (Idx n) := by
  let e : Idx n → (Fin n ⊕ Fin n ⊕ Fin n) ⊕ Fin 3 := fun
    | .re j => .inl (.inl j) | .re1 j => .inl (.inr (.inl j)) | .im j => .inl (.inr (.inr j))
    | .D => .inr 0 | .P => .inr 1 | .Q => .inr 2
  refine Finite.of_injective e ?_
  intro a b h
  cases a <;> cases b <;> simp_all [e]

/-- The functions to prepare, on the box (through `wide`). -/
def fam (F : (Fin n → ℂ) → ℂ) (G : Fin n → (Fin n → ℂ) → ℂ) :
    Idx n → BoxSpace (n + n) → ℝ
  | .re j => fun y => (Zc (wide y) j).re
  | .re1 j => fun y => (Zc (wide y) j).re - 1
  | .im j => fun y => (Zc (wide y) j).im
  | .D => fun y => tame (Dfun G (Zc (wide y)))
  | .P => fun y => (bnd (F (Zc (wide y)))).re
  | .Q => fun y => (bnd (F (Zc (wide y)))).im

lemma sa_fam {F : (Fin n → ℂ) → ℂ} {G : Fin n → (Fin n → ℂ) → ℂ} (hF : SA ∅ F)
    (hG : ∀ j, SA ∅ (G j)) (a : Idx n) : SA ∅ (fam F G a) := by
  have h1 : SA ∅ (fun y : BoxSpace (n + n) => Zc (wide y)) := sa_Zc.comp wide_sa
  have h2 := sa_Dfun hG
  have h3 := sa_bnd
  have h4 := sa_tame
  cases a <;> simp only [fam] <;> sadef

/-- **S1: finiteness of `KD`.** -/
theorem kd_finite {F : (Fin n → ℂ) → ℂ} {G : Fin n → (Fin n → ℂ) → ℂ} (hF : HasPartials F G)
    (hG : ∀ j, Continuous (G j)) (hFsa : SA ∅ F) (hGsa : ∀ j, SA ∅ (G j)) :
    (KD F G).Finite := by
  obtain ⟨ι, _, σ, hcov, hσ⟩ := Rect.complete (n + n) (fam F G) (sa_fam hFsa hGsa)
  -- the charts in `ℂ^n`
  let φ : ι → BoxSpace (n + n) → Fin n → ℂ := fun i w => Zc (wide (σ i w))
  have hφ : ∀ i, CoordReady (φ i) := fun i =>
    ⟨fun j => (hσ i).2 (.re j), fun j => (hσ i).2 (.re1 j), fun j => (hσ i).2 (.im j)⟩
  choose T hTfin hT using fun i =>
    chart_finite hF (hφ i) ((hσ i).2 .D) ((hσ i).2 .P) ((hσ i).2 .Q)
  refine (Set.finite_iUnion hTfin).subset ?_
  intro c ⟨z, hzD, hzF⟩
  by_contra hc
  simp only [mem_iUnion, not_exists] at hc
  -- in each chart, a neighbourhood of `c` is excluded
  have hex : ∀ i, ∃ η > 0, ∀ w ∈ (box : Set (BoxSpace (n + n))),
      ¬ (Dfun G (φ i w) < η ∧ ‖F (φ i w) - c‖ < η) := by
    intro i
    by_contra h
    push Not at h
    choose w hw hwD hwF using fun k : ℕ => h (1 / ((k:ℝ) + 1)) Nat.one_div_pos_of_nat
    refine hc i (hT i w c hw ?_ ?_)
    · exact squeeze_zero (fun k => Dfun_nonneg G _) (fun k => (hwD k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => (hwF k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
  choose η hη0 hη using hex
  obtain ⟨e, he, he0⟩ : ∃ e, (∀ i, e < η i) ∧ 0 < e := by
    have h1 : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, e < η i :=
      Filter.eventually_all.mpr fun i => (eventually_lt_nhds (hη0 i)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨e, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨e, h1, h2⟩
  -- a point of the sequence close to `c` with small `D`
  have hev : ∀ᶠ k in atTop, Dfun G (z k) < e / 2 ∧ ‖F (z k) - c‖ < e / 2 := by
    have h1 := (tendsto_order.mp hzD).2 (e / 2) (by linarith)
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hzF)
    have h3 := (tendsto_order.mp h2).2 (e / 2) (by linarith)
    exact h1.and h3
  obtain ⟨k, hk1, hk2⟩ := hev.exists
  obtain ⟨x, hx⟩ := Zc_surj (z k)
  obtain ⟨y, hy, hyx⟩ : x ∈ wide '' box := by rw [wide_image]; trivial
  -- continuity at `y`
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt
  have hcont : ContinuousAt (fun y => (Dfun G (Zc (wide y)), F (Zc (wide y)))) y := by
    have hw : ContinuousAt wide y := wide_smooth.continuousOn.continuousAt (open_box.mem_nhds hy)
    have hZ : ContinuousAt (fun y => Zc (wide y)) y := continuous_Zc.continuousAt.comp hw
    exact ((continuous_Dfun hG).continuousAt.comp hZ).prodMk (hFc.continuousAt.comp hZ)
  have hU : {q : ℝ × ℂ | q.1 < e ∧ ‖q.2 - c‖ < e} ∈ 𝓝 (Dfun G (Zc (wide y)), F (Zc (wide y))) := by
    refine IsOpen.mem_nhds ?_ ?_
    · exact (isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)
    · rw [hyx, hx]
      exact ⟨by linarith, by linarith⟩
  have hV := hcont.preimage_mem_nhds hU
  have hcl := hcov.dense hy
  obtain ⟨y', hy'V, hy'U⟩ := mem_closure_iff_nhds.mp hcl _ hV
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp hy'U
  exact hη i w hw ⟨hy'V.1.trans (he i), hy'V.2.trans (he i)⟩

end Problem26.S1
