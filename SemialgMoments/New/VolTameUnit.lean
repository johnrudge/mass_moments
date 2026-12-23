module

public import SemialgMoments.New.VolTameGeneric
public import SemialgMoments.K.RectCert
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units

/-!
# Units depend analytically on a generic parameter

Let `t₀` be generic and let `f` be a unit of the rectilinearisation theorem (`K.Rect.Gate`) with
coefficients definable from `t₀`. If `G` is semialgebraic over `∅` and `G(t₀,·) = f` on the closed
cube, then `t ↦ G(t,·)` is, near `t₀`, an analytic map into the Banach algebra `C([0,1]^n)`
(`gate_good`). The proof is by induction on `f`; the inductive step is the analytic implicit
function theorem in that Banach algebra (`ift`).
-/

open MeasureTheory Set Filter Topology Problem26
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.Rect (BoxSpace box tile box_tile compact_tile mem_tile)
open scoped ContDiff

@[expose] public section
noncomputable section

namespace SemialgMoments.VolTame

/-! ## A simple root of a polynomial with analytic coefficients -/

/-- A continuous solution of a polynomial equation with analytic coefficients in a commutative
Banach algebra is analytic if the derivative of the polynomial is invertible. -/
theorem ift {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {κ : Type*} (s : Finset κ)
    (c : κ → E → B) (e : κ → ℕ) {t₀ : E} {Ψ : E → B} (hc : ∀ i ∈ s, ContDiffAt ℝ ω (c i) t₀)
    (hΨ : ContinuousAt Ψ t₀) (h0 : ∀ᶠ t in 𝓝 t₀, ∑ i ∈ s, c i t * Ψ t ^ e i = 0)
    (hu : IsUnit (∑ i ∈ s, c i t₀ * (e i * Ψ t₀ ^ (e i - 1)))) : ContDiffAt ℝ ω Ψ t₀ := by
  let f : E × B → B := fun p => ∑ i ∈ s, c i p.1 * p.2 ^ e i
  let u : E × B := (t₀, Ψ t₀)
  have hf : ContDiffAt ℝ ω f u := by
    refine ContDiffAt.sum fun i hi => ContDiffAt.mul ?_ (contDiffAt_snd.pow _)
    exact ContDiffAt.comp (g := c i) (f := Prod.fst) u (hc i hi) contDiffAt_fst
  set D : B := ∑ i ∈ s, c i t₀ * (e i * Ψ t₀ ^ (e i - 1)) with hD
  have h1 : HasFDerivAt (fun W : B => f (t₀, W)) (ContinuousLinearMap.mul ℝ B D) (Ψ t₀) := by
    have h2 : HasFDerivAt (fun W : B => f (t₀, W))
        (∑ i ∈ s, c i t₀ • ((e i • Ψ t₀ ^ (e i - 1)) • ContinuousLinearMap.id ℝ B)) (Ψ t₀) :=
      HasFDerivAt.fun_sum fun i _ => ((hasFDerivAt_id (Ψ t₀)).pow (e i)).const_mul (c i t₀)
    refine h2.congr_fderiv ?_
    ext x
    simp [hD, mul_assoc]
  have h2 : fderiv ℝ f u ∘L .inr ℝ E B = ContinuousLinearMap.mul ℝ B D := by
    have h3 : HasFDerivAt (fun W : B => f (t₀, W)) (fderiv ℝ f u ∘L .inr ℝ E B) (Ψ t₀) := by
      have h4 : HasFDerivAt f (fderiv ℝ f u) (t₀, Ψ t₀) :=
        (hf.differentiableAt (by simp)).hasFDerivAt
      exact h4.comp (Ψ t₀) (hasFDerivAt_prodMk_right t₀ (Ψ t₀))
    exact h3.unique h1
  have hinv : (fderiv ℝ f u ∘L .inr ℝ E B).IsInvertible := by
    rw [h2]
    obtain ⟨v, hv⟩ := hu
    refine .of_inverse (g := ContinuousLinearMap.mul ℝ B (↑v⁻¹ : B)) ?_ ?_ <;>
      (ext x; simp [← hv])
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  have h3 := hf.eventually_apply_eq_iff_implicitFunction hω hinv
  have hfu : f u = 0 := h0.self_of_nhds
  have ht : Tendsto (fun t => (t, Ψ t)) (𝓝 t₀) (𝓝 u) := continuousAt_id.prodMk hΨ
  refine (hf.contDiffAt_implicitFunction hω hinv).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually h3, h0] with t h4 h5
  exact (h4.1 (h5.trans hfu.symm)).symm

/-! ## Constants -/

variable {r : ℕ} {t₀ : Fin r → ℝ}

theorem spread_adjoin {x : ℝ} (hx : x ∈ IntermediateField.adjoin ℚ (range t₀)) :
    ∃ γ : (Fin r → ℝ) → ℝ, SA ∅ γ ∧ γ t₀ = x ∧ ContDiffAt ℝ ω γ t₀ := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨fun t => t i, SA.self.app i, rfl, contDiffAt_pi.1 contDiffAt_id i⟩
  | algebraMap q => exact ⟨fun _ => q, SA.ratCast q, rfl, contDiffAt_const⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl, ha'⟩ := hx
    obtain ⟨b, hb, rfl, hb'⟩ := hy
    exact ⟨fun t => a t + b t, ha.add hb, rfl, ha'.add hb'⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl, ha'⟩ := hx
    obtain ⟨b, hb, rfl, hb'⟩ := hy
    exact ⟨fun t => a t * b t, ha.mul hb, rfl, ha'.mul hb'⟩
  | inv x _ hx =>
    obtain ⟨a, ha, rfl, ha'⟩ := hx
    by_cases h0 : a t₀ = 0
    · exact ⟨fun _ => 0, SA.zero, by simp [h0], contDiffAt_const⟩
    · exact ⟨fun t => (a t)⁻¹, ha.inv, rfl, ha'.inv h0⟩

/-- A semialgebraic function of `t` alone is analytic at a generic point. -/
theorem Generic.contDiffAt (h : Generic t₀) {γ : (Fin r → ℝ) → ℝ} (hγ : SA ∅ γ) :
    ContDiffAt ℝ ω γ t₀ := by
  have hc : γ t₀ ∈ paramField t₀ := mem_paramField_of_const
    (SA.const_image hγ.of_empty (SA.pi fun i => SA.of_mem (mem_range_self i)))
  have hint : IsIntegral (IntermediateField.adjoin ℚ (range t₀)) (γ t₀) :=
    (mem_paramField.1 hc).isIntegral
  set q := minpoly (IntermediateField.adjoin ℚ (range t₀)) (γ t₀) with hq
  choose a ha ha0 ha' using fun j => spread_adjoin (q.coeff j).2
  refine ift (Finset.range (q.natDegree + 1)) a id (fun j _ => ha' j) (h.continuousAt hγ) ?_ ?_
  · refine h _ (by simp only [id]; sadef) ?_
    have h1 := minpoly.aeval (IntermediateField.adjoin ℚ (range t₀)) (γ t₀)
    rw [← hq, Polynomial.aeval_eq_sum_range] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha0]; rfl
  · have hsep : q.Separable := (minpoly.irreducible hint).separable
    have h1 := hsep.aeval_derivative_ne_zero (minpoly.aeval _ (γ t₀))
    have h2 : Polynomial.aeval (γ t₀) (Polynomial.derivative q) =
        ∑ j ∈ Finset.range (q.natDegree + 1), a j t₀ * ((id j : ℕ) * γ t₀ ^ (id j - 1)) := by
      rw [Polynomial.derivative_apply, Polynomial.sum_over_range _ (by simp), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ha0]
      simp [mul_assoc]
    rw [← h2]
    exact h1.isUnit

/-! ## Families of continuous functions on the closed cube -/

variable {n : ℕ}

instance compactSpace_tile : CompactSpace (tile : Set (BoxSpace n)) :=
  isCompact_iff_compactSpace.1 compact_tile

theorem sa_tile {k : Set ℝ} : SA k (fun y : BoxSpace n => y ∈ (tile : Set (BoxSpace n))) := by
  simp only [mem_tile, mem_Icc]
  sadef

open scoped Classical in
/-- The map `t ↦ G(t,·) ∈ C([0,1]^n)` (zero where `G(t,·)` is not continuous). -/
def slice (G : (Fin r → ℝ) → BoxSpace n → ℝ) (t : Fin r → ℝ) : C((tile : Set (BoxSpace n)), ℝ) :=
  if h : ContinuousOn (G t) tile then ⟨tile.domRestrict (G t), h.domRestrict⟩ else 0

theorem slice_apply {G : (Fin r → ℝ) → BoxSpace n → ℝ} {t : Fin r → ℝ}
    (h : ContinuousOn (G t) tile) (y : (tile : Set (BoxSpace n))) : slice G t y = G t y := by
  simp only [slice, dite_eq_left h]; rfl

variable {G : (Fin r → ℝ) → BoxSpace n → ℝ}

theorem Generic.cont_near (h : Generic t₀)
    (hG : SA ∅ (fun q : (Fin r → ℝ) × BoxSpace n => G q.1 q.2)) (hc : ContinuousOn (G t₀) tile) :
    ∀ᶠ t in 𝓝 t₀, ContinuousOn (G t) tile := by
  have h1 : SA ∅ (fun t : Fin r → ℝ => ∀ y : BoxSpace n, y ∈ (tile : Set (BoxSpace n)) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z : BoxSpace n, z ∈ (tile : Set (BoxSpace n)) →
        dist z y < δ → dist (G t z) (G t y) < ε) := by
    have := sa_tile (k := ∅) (n := n)
    sadef
  refine h _ (h1.congr' fun t => ?_) hc
  rw [Metric.continuousOn_iff]

theorem Generic.slice_continuousAt (h : Generic t₀)
    (hG : SA ∅ (fun q : (Fin r → ℝ) × BoxSpace n => G q.1 q.2)) (hc : ContinuousOn (G t₀) tile) :
    ContinuousAt (slice G) t₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ (tile : Set (BoxSpace n)), y ∈ (tile : Set (BoxSpace n)) →
      |G t y - G t₀ y| < ε / 2 := by
    refine compact_tile.eventually_forall_of_forall_eventually fun y₀ hy₀ => ?_
    obtain ⟨δ, hδ, h2⟩ := h.joint sa_tile hG hc y₀ hy₀ (ε / 4) (by positivity)
    have h3 : ∀ᶠ z : (Fin r → ℝ) × BoxSpace n in 𝓝 (t₀, y₀), dist z (t₀, y₀) < δ :=
      Metric.ball_mem_nhds _ hδ
    filter_upwards [h3] with z hz hzt
    rw [Prod.dist_eq, max_lt_iff] at hz
    have a := h2 z.1 hz.1 z.2 hzt hz.2
    have b := h2 t₀ (by simpa using hδ) z.2 hzt hz.2
    rw [abs_sub_comm] at b
    have := abs_sub_le (G z.1 z.2) (G t₀ y₀) (G t₀ z.2)
    linarith
  filter_upwards [h1, h.cont_near hG hc] with t h2 h3
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).2 fun y => ?_) (half_lt_self hε)
  rw [slice_apply h3, slice_apply hc, Real.dist_eq]
  exact (h2 y y.2 y.2).le

/-! ## Units -/

variable [K.Coeff]

theorem gate_sa {f : BoxSpace n → ℝ} (hf : K.Rect.Gate f) :
    ∃ g : BoxSpace n → ℝ, SA K.kk g ∧ EqOn f g tile := by
  obtain ⟨T, i, rfl⟩ := hf.system
  obtain ⟨g, hg, h⟩ := T.exists_sa
  exact ⟨fun x => g x i, hg.app i, fun x hx => (congrFun (h hx) i).symm⟩

/-- **Units are analytic in the parameter.** -/
theorem gate_good (h : Generic t₀) (hk : ∀ x ∈ K.kk, SA.Const (range t₀) x) {f : BoxSpace n → ℝ}
    (hf : K.Rect.Gate f) : ∀ G : (Fin r → ℝ) → BoxSpace n → ℝ,
      SA ∅ (fun q : (Fin r → ℝ) × BoxSpace n => G q.1 q.2) → EqOn (G t₀) f tile →
      ContDiffAt ℝ ω (slice G) t₀ := by
  induction hf with
  | coord i =>
    intro G hG hGf
    have h1 : ∀ᶠ t in 𝓝 t₀, ∀ y : BoxSpace n, y ∈ (tile : Set (BoxSpace n)) → G t y = y i := by
      refine h _ ?_ hGf
      have := sa_tile (k := ∅) (n := n)
      sadef
    refine (contDiffAt_const (c := (⟨fun y => y.1 i, (continuous_apply i).comp continuous_subtype_val⟩ :
      C((tile : Set (BoxSpace n)), ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with t ht
    have hc : ContinuousOn (G t) tile :=
      (continuous_apply i).continuousOn.congr fun y hy => ht y hy
    ext y
    rw [slice_apply hc]; exact ht y y.2
  | @root f ι _ a ha hfc P hs ih =>
    intro G hG hGf
    have := Fintype.ofFinite ι
    -- spread the coefficient functions
    have hA : ∀ i, ∃ A : (Fin r → ℝ) → BoxSpace n → ℝ,
        SA ∅ (fun q : (Fin r → ℝ) × BoxSpace n => A q.1 q.2) ∧ EqOn (A t₀) (a i) tile := fun i => by
      obtain ⟨g, hg, hg'⟩ := gate_sa (ha i)
      obtain ⟨A, hA, hA'⟩ := spread_fun (hg.change_coeff hk)
      exact ⟨A, hA, fun y hy => (hA' y).trans (hg' hy).symm⟩
    choose A hA hAa using hA
    have hAc : ∀ i, ContinuousOn (A i t₀) tile := fun i => (ha i).cont.congr (hAa i)
    have hC : ∀ m : Option ι →₀ ℕ, ∃ γ : (Fin r → ℝ) → ℝ, SA ∅ γ ∧
        γ t₀ = AddMonoidAlgebra.coeff P m := fun m =>
      spread_const (hk _ (AddMonoidAlgebra.coeff P m).2)
    choose γ hγ hγ0 using hC
    have hGc : ContinuousOn (G t₀) tile := hfc.congr hGf
    -- the equation
    have heval : ∀ x w, MvPolynomial.aeval (fun i : Option ι => i.elim w (fun j => a j x)) P =
        ∑ m ∈ P.support, γ m t₀ * (∏ i, a i x ^ m (some i)) * w ^ m none := fun x w => by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fintype.prod_option, hγ0]
      simp only [Option.elim]
      change (AddMonoidAlgebra.coeff P m : ℝ) * _ = _
      ring
    refine ift P.support (fun m t => algebraMap ℝ C((tile : Set (BoxSpace n)), ℝ) (γ m t) *
      ∏ i, slice (A i) t ^ m (some i)) (fun m => m none) (fun m _ => ?_)
      (h.slice_continuousAt hG hGc) ?_ ?_
    · refine ContDiffAt.mul ?_ (contDiffAt_prod fun i _ => (ih i (A i) (hA i) (hAa i)).pow _)
      exact (algebraMapCLM ℝ C((tile : Set (BoxSpace n)), ℝ)).contDiff.contDiffAt.comp t₀
        (h.contDiffAt (hγ m))
    · have h1 : ∀ᶠ t in 𝓝 t₀, ∀ y : BoxSpace n, y ∈ (tile : Set (BoxSpace n)) →
          ∑ m ∈ P.support, γ m t * (∏ i, A i t y ^ m (some i)) * G t y ^ m none = 0 := by
        refine h _ ?_ fun y hy => ?_
        · have h2 := sa_tile (k := ∅) (n := n)
          refine SA.all (p := fun (t : Fin r → ℝ) (y : BoxSpace n) =>
            y ∈ (tile : Set (BoxSpace n)) →
            ∑ m ∈ P.support, γ m t * (∏ i, A i t y ^ m (some i)) * G t y ^ m none = 0) ?_
          refine (h2.comp SA.self.snd).imp (SA.eq (SA.sum fun m _ => ?_) SA.zero)
          exact (((hγ m).comp SA.self.fst).mul (SA.prod fun i _ => (hA i).pow _)).mul (hG.pow _)
        · have h3 := (hs y hy).1
          simp only at h3
          rw [heval] at h3
          rw [← h3]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hGf hy]
          congr 2
          exact Finset.prod_congr rfl fun i _ => by rw [hAa i hy]
      have h2 : ∀ᶠ t in 𝓝 t₀, ∀ i, ContinuousOn (A i t) tile :=
        eventually_all.2 fun i => h.cont_near (hA i) (hAc i)
      filter_upwards [h1, h2, h.cont_near hG hGc] with t h3 h4 h5
      ext y
      have halg : ∀ c : ℝ, algebraMap ℝ C((tile : Set (BoxSpace n)), ℝ) c y = c := fun c => by
        rw [algebraMap_apply]; simp
      have h6 := h3 y y.2
      rw [ContinuousMap.coe_sum, Finset.sum_apply]
      simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.prod_apply,
        slice_apply h5, slice_apply (h4 _), halg, ContinuousMap.zero_apply]
      exact h6
    · rw [ContinuousMap.isUnit_iff_forall_ne_zero]
      intro y
      have halg : ∀ c : ℝ, algebraMap ℝ C((tile : Set (BoxSpace n)), ℝ) c y = c := fun c => by
        rw [algebraMap_apply]; simp
      have h3 := (hs y y.2).2
      have h4 : HasDerivAt (fun w : ℝ => MvPolynomial.aeval
          (fun i : Option ι => i.elim w (fun j => a j y)) P)
          (∑ m ∈ P.support, γ m t₀ * (∏ i, a i y ^ m (some i)) *
            (m none * f y ^ (m none - 1))) (f y) := by
        simp only [heval]
        exact HasDerivAt.fun_sum fun m _ => (hasDerivAt_pow (m none) (f y)).const_mul _
      rw [h4.deriv] at h3
      convert h3 using 1
      rw [ContinuousMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.prod_apply,
        slice_apply hGc, slice_apply (hAc _), halg,
        ContinuousMap.natCast_apply, hGf y.2]
      congr 2
      exact Finset.prod_congr rfl fun i _ => by rw [hAa i y.2]

end SemialgMoments.VolTame

end
