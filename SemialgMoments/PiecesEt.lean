module

public import SemialgMoments.Et
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GateSystem

/-!
# Étale data from a square polynomial system (paper, Proposition 3.3)

`etOfEqns p hp`: if the vertical Jacobian of the `ℚ`-system `p` (in `n` base and `M` fibre
variables) is non-zero at every complex zero, the zero set is the `Y` of some `EtData n (n + M)`.
-/

open MeasureTheory MvPolynomial Filter Topology Set
open OAI.NumberTheory.Transcendence Geo Problem26 Problem26.Thimble PolyImplicit

@[expose] public section
noncomputable section

namespace SemialgMoments.PiecesEt

variable {n M : ℕ}

/-- base coordinates -/
def bs (Z : Fin (n + M) → ℂ) : Fin n → ℂ := fun j => Z (Fin.castAdd M j)
/-- fibre coordinates -/
def fb (Z : Fin (n + M) → ℂ) : Fin M → ℂ := fun i => Z (Fin.natAdd n i)

lemma bs_append (z : Fin n → ℂ) (w : Fin M → ℂ) : bs (Fin.append z w) = z :=
  funext fun j => Fin.append_left z w j
lemma fb_append (z : Fin n → ℂ) (w : Fin M → ℂ) : fb (Fin.append z w) = w :=
  funext fun j => Fin.append_right z w j

lemma ext_bf {Z Z' : Fin (n + M) → ℂ} (h : bs Z = bs Z') (h' : fb Z = fb Z') : Z = Z' := by
  funext i
  induction i using Fin.addCases with
  | left i => exact congrFun h i
  | right i => exact congrFun h' i

lemma append_bf (Z : Fin (n + M) → ℂ) : Fin.append (bs Z) (fb Z) = Z :=
  ext_bf (bs_append _ _) (fb_append _ _)

lemma norm_bs (Z Z' : Fin (n + M) → ℂ) : ‖bs Z - bs Z'‖ ≤ ‖Z - Z'‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm (Z - Z') (Fin.castAdd M j)

@[fun_prop] lemma continuous_bs : Continuous (bs (n := n) (M := M)) := by unfold bs; fun_prop
@[fun_prop] lemma continuous_fb : Continuous (fb (n := n) (M := M)) := by unfold fb; fun_prop

/-- `bs` as a continuous linear map. -/
def bsL : (Fin (n + M) → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castAdd M j)

/-- The zero set. -/
def Yp (p : Rect.Eqns n M) : Set (Fin (n + M) → ℂ) :=
  {Z | ∀ i, aeval (Sum.elim (bs Z) (fb Z)) (p i) = 0}

variable (p : Rect.Eqns n M)

lemma continuous_elim : Continuous fun Z : Fin (n + M) → ℂ => Sum.elim (bs Z) (fb Z) := by
  apply continuous_pi
  rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, bs, fb] <;> fun_prop

lemma closed_Yp : IsClosed (Yp p) := by
  have : Yp p = ⋂ i, {Z | aeval (Sum.elim (bs Z) (fb Z)) (p i) = 0} := by ext; simp [Yp]
  rw [this]
  exact isClosed_iInter fun i => isClosed_eq
    ((contDiff_aeval (n := 1) (p i)).continuous.comp continuous_elim) continuous_const

lemma sa_Yp : SA ∅ (· ∈ Yp p) := by
  have he : SA ∅ (fun Z : Fin (n + M) → ℂ => Sum.elim (bs Z) (fb Z)) :=
    SA.pi (by rintro (i|j) <;> simp [bs, fb] <;> sadef)
  have hp (i) : SA ∅ (fun Z : Fin (n + M) → ℂ => aeval (Sum.elim (bs Z) (fb Z)) (p i)) :=
    SA.mv_aeval _ he (fun _ => SA.ratCast _)
  simp only [Yp, mem_ofPred]
  sadef

/-- A box around `y₀ ∈ Y` in which the fibres of `Y` have exactly one point. -/
def Tb (y₀ : Fin (n + M) → ℂ) (ε δ : ℝ) (x : Fin (n + M) → ℂ) : Prop :=
  y₀ ∈ Yp p ∧ 0 < ε ∧ 0 < δ ∧ ‖x - y₀‖ < ε / 3 ∧ ‖bs x - bs y₀‖ < δ ∧
    ∀ z : Fin n → ℂ, ‖z - bs y₀‖ < δ → ∃ y ∈ Yp p, bs y = z ∧ ‖y - y₀‖ < ε / 3 ∧
      ∀ y' ∈ Yp p, bs y' = z → ‖y' - y₀‖ < ε → y' = y

/-- `y` is the unique nearest point of `Y` in the fibre of `x`. -/
def Nr (x y : Fin (n + M) → ℂ) : Prop :=
  y ∈ Yp p ∧ bs y = bs x ∧ ∀ y' ∈ Yp p, bs y' = bs x → y' ≠ y → ‖y - x‖ < ‖y' - x‖

variable {p}

lemma Nr.unique {x y y' : Fin (n + M) → ℂ} (h : Nr p x y) (h' : Nr p x y') : y = y' := by
  by_contra hne
  exact lt_asymm (h.2.2 y' h'.1 h'.2.1 (Ne.symm hne)) (h'.2.2 y h.1 h.2.1 hne)

lemma Tb.nr {y₀ x : Fin (n + M) → ℂ} {ε δ : ℝ} (h : Tb p y₀ ε δ x) :
    ∃ y, Nr p x y ∧ ‖y - y₀‖ < ε / 3 := by
  obtain ⟨_, hε, _, hx, hb, hz⟩ := h
  obtain ⟨y, hy, hyb, hyn, hu⟩ := hz _ hb
  refine ⟨y, ⟨hy, hyb, fun y' hy' hb' hne => ?_⟩, hyn⟩
  have h1 : ε ≤ ‖y' - y₀‖ := by
    by_contra hlt
    exact hne (hu y' hy' hb' (not_le.mp hlt))
  have h2 : ‖y - x‖ ≤ ‖y - y₀‖ + ‖x - y₀‖ := by
    have := norm_sub_le (y - y₀) (x - y₀); simpa using this
  have h3 : ‖y' - y₀‖ ≤ ‖y' - x‖ + ‖x - y₀‖ := by
    have := norm_add_le (y' - x) (x - y₀); simpa using this
  linarith

variable (p)

open Classical in
/-- The retraction. -/
def sg (x : Fin (n + M) → ℂ) : Fin (n + M) → ℂ := if h : ∃ y, Nr p x y then h.choose else 0

/-- Its domain. -/
def Op : Set (Fin (n + M) → ℂ) := {x | ∃ y₀ : Fin (n + M) → ℂ, ∃ ε δ : ℝ, Tb p y₀ ε δ x}

variable {p}

lemma sg_eq {x y : Fin (n + M) → ℂ} (h : Nr p x y) : sg p x = y := by
  have hex : ∃ y, Nr p x y := ⟨y, h⟩
  rw [sg, dite_eq_left hex]
  exact hex.choose_spec.unique h

variable (p)

lemma sa_sg : SA ∅ (sg p) := by
  have hY := sa_Yp p
  have hN : SA ∅ (fun t : (Fin (n + M) → ℂ) × (Fin (n + M) → ℂ) => Nr p t.1 t.2) := by
    unfold Nr bs
    sadef
  refine SA.of_unique (p := fun x y => Nr p x y ∨ ((¬ ∃ y', Nr p x y') ∧ y = 0))
    (by sadef) (fun x => ?_) fun x y h => ?_
  · by_cases h : ∃ y, Nr p x y
    · left; obtain ⟨y, hy⟩ := h; rw [sg_eq hy]; exact hy
    · right; exact ⟨h, by rw [sg, dite_eq_right h]⟩
  · rcases h with h | ⟨h, rfl⟩
    · exact sg_eq h
    · rw [sg, dite_eq_right h]

lemma sa_Op : SA ∅ (· ∈ Op p) := by
  have hY := sa_Yp p
  simp only [Op, Tb, mem_ofPred]
  unfold bs
  sadef

lemma open_Op : IsOpen (Op p) := by
  have : Op p = ⋃ (y₀ : Fin (n + M) → ℂ) (ε : ℝ) (δ : ℝ), {x | Tb p y₀ ε δ x} := by
    ext; simp [Op]
  rw [this]
  refine isOpen_iUnion fun y₀ => isOpen_iUnion fun ε => isOpen_iUnion fun δ => ?_
  unfold Tb
  refine isOpen_const.and (isOpen_const.and (isOpen_const.and (IsOpen.and ?_ (IsOpen.and ?_ isOpen_const))))
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const

variable (hp : ∀ z : Fin n ⊕ Fin M → ℂ, (∀ i, aeval z (p i) = 0) → PolyImplicit.jac p z ≠ 0)

variable {p}

lemma solution_of_mem (hp : ∀ z : Fin n ⊕ Fin M → ℂ, (∀ i, aeval z (p i) = 0) →
    PolyImplicit.jac p z ≠ 0) {Z : Fin (n + M) → ℂ} (hZ : Z ∈ Yp p) : Solution p (bs Z) (fb Z) :=
  ⟨hZ, hp _ hZ⟩

lemma mem_of_solution {z : Fin n → ℂ} {w : Fin M → ℂ} (h : Solution p z w) :
    Fin.append z w ∈ Yp p := by
  intro i; rw [bs_append, fb_append]; exact h.1 i

lemma continuous_append : Continuous fun t : Fin n ⊕ Fin M → ℂ =>
    (Fin.append (t ∘ Sum.inl) (t ∘ Sum.inr) : Fin (n + M) → ℂ) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact continuous_apply _
  | right i => simp only [Fin.append_right]; exact continuous_apply _

include hp in
/-- Local sections through a point of `Y`. -/
lemma loc_sec {y : Fin (n + M) → ℂ} (hy : y ∈ Yp p) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin n → ℂ) → (Fin M → ℂ), g (bs y) = fb y ∧ DifferentiableAt ℂ g (bs y) ∧
      ∀ᶠ z in 𝓝 (bs y), ‖Fin.append z (g z) - y‖ < ε ∧ Fin.append z (g z) ∈ Yp p := by
  have hU : {t : Fin n ⊕ Fin M → ℂ | ‖(Fin.append (t ∘ Sum.inl) (t ∘ Sum.inr) : Fin (n + M) → ℂ)
      - y‖ < ε} ∈ 𝓝 (Sum.elim (bs y) (fb y)) := by
    refine (isOpen_lt (continuous_append.sub continuous_const).norm
      continuous_const).mem_nhds ?_
    simp [append_bf, hε]
  obtain ⟨g, hg, hd, he⟩ := (solution_of_mem hp hy).local_exists hU
  refine ⟨g, hg, hd.differentiableAt (by simp), ?_⟩
  filter_upwards [he] with z hz
  exact ⟨by simpa using hz.1, mem_of_solution hz.2⟩

include hp in
lemma Yp_sub : Yp p ⊆ Op p := by
  intro y hy
  obtain ⟨U, hUo, hU, huniq⟩ := exists_uniq_nbhd (isCompact_singleton (x := bs y))
    (f := fun _ => fb y) continuousOn_const (p := p)
    (by rintro x rfl; exact solution_of_mem hp hy)
  have h1 : (fun Z : Fin (n + M) → ℂ => Sum.elim (bs Z) (fb Z)) ⁻¹' U ∈ 𝓝 y :=
    (hUo.preimage continuous_elim).mem_nhds (hU _ rfl)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h1
  obtain ⟨g, hg, -, he⟩ := loc_sec hp hy (ε := ε / 3) (by positivity)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨y, ε, δ, hy, hε, hδ, by simpa using hε, by simpa using hδ, fun z hz => ?_⟩
  obtain ⟨h2, h3⟩ := hd (by rwa [dist_eq_norm])
  refine ⟨_, h3, bs_append _ _, h2, fun y' hy' hb' hn => ?_⟩
  have e1 : y' ∈ Metric.ball y ε := by rwa [Metric.mem_ball, dist_eq_norm]
  have e2 : (Fin.append z (g z) : Fin (n + M) → ℂ) ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have e1 := hb e1
  have e2 := hb e2
  simp only [mem_preimage, hb'] at e1
  simp only [mem_preimage, bs_append, fb_append] at e2
  refine ext_bf (hb'.trans (bs_append _ _).symm) ?_
  rw [fb_append]
  have s1 := solution_of_mem hp hy'
  have s2 := solution_of_mem hp h3
  rw [hb'] at s1
  rw [bs_append, fb_append] at s2
  exact huniq z _ _ e1 e2 s1 s2

include hp in
lemma sg_loc {x : Fin (n + M) → ℂ} (hx : x ∈ Op p) :
    ∃ g : (Fin n → ℂ) → (Fin M → ℂ), DifferentiableAt ℂ g (bs x) ∧
      sg p =ᶠ[𝓝 x] fun x' => Fin.append (bs x') (g (bs x')) := by
  obtain ⟨y₀, ε, δ, hT⟩ := hx
  obtain ⟨y, hy, hyn⟩ := hT.nr
  have hε := hT.2.1
  obtain ⟨g, hg, hd, he⟩ := loc_sec hp hy.1 (ε := ε / 3) (by positivity)
  rw [hy.2.1] at hg hd he
  refine ⟨g, hd, ?_⟩
  have h1 : ∀ᶠ x' in 𝓝 x, Tb p y₀ ε δ x' := by
    have ho : IsOpen {x | Tb p y₀ ε δ x} := by
      unfold Tb
      refine isOpen_const.and (isOpen_const.and (isOpen_const.and (IsOpen.and ?_
        (IsOpen.and ?_ isOpen_const))))
      · exact isOpen_lt (by fun_prop) continuous_const
      · exact isOpen_lt (by fun_prop) continuous_const
    exact ho.mem_nhds hT
  have h2 := (continuous_bs.tendsto x).eventually he
  filter_upwards [h1, h2] with x' hT' hx'
  obtain ⟨y', hy', hyn'⟩ := hT'.nr
  rw [sg_eq hy']
  obtain ⟨_, _, _, _, hb, hz⟩ := hT'
  obtain ⟨u, _, _, _, hu⟩ := hz _ hb
  rw [hu y' hy'.1 hy'.2.1 (by linarith)]
  refine (hu _ hx'.2 (bs_append _ _) ?_).symm
  have := norm_add_le (Fin.append (bs x') (g (bs x')) - y) (y - y₀)
  rw [sub_add_sub_cancel] at this
  linarith [hx'.1]

/-- `z ↦ (z, g z)` after `bs` is differentiable, with derivative factoring through `bs`. -/
lemma sec_hasFDerivAt {g : (Fin n → ℂ) → (Fin M → ℂ)} {x : Fin (n + M) → ℂ}
    (hd : DifferentiableAt ℂ g (bs x)) :
    ∃ L : (Fin n → ℂ) →L[ℂ] (Fin (n + M) → ℂ),
      HasFDerivAt (fun x' : Fin (n + M) → ℂ =>
        (Fin.append (bs x') (g (bs x')) : Fin (n + M) → ℂ)) (L.comp bsL) x := by
  have h1 : DifferentiableAt ℂ (fun z => (Fin.append z (g z) : Fin (n + M) → ℂ)) (bs x) := by
    rw [differentiableAt_pi]
    intro i
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact differentiableAt_apply i _
    | right i => simp only [Fin.append_right]; exact (differentiableAt_pi.mp hd) i
  exact ⟨_, h1.hasFDerivAt.comp x (bsL (n := n) (M := M)).hasFDerivAt⟩

/-- Étale data from a square system whose Jacobian is non-zero at every complex zero. -/
def etOfEqns (p : Rect.Eqns n M)
    (hp : ∀ z : Fin n ⊕ Fin M → ℂ, (∀ i, aeval z (p i) = 0) → PolyImplicit.jac p z ≠ 0) :
    EtData n (n + M) where
  c := Fin.castAdd M
  c_inj := Fin.castAdd_injective n M
  Y := Yp p
  O := Op p
  σ := sg p
  closed_Y := closed_Yp p
  sa_Y := sa_Yp p
  open_O := open_Op p
  sa_O := sa_Op p
  sa_σ := sa_sg p
  Y_sub := Yp_sub hp
  σ_mem := fun x ⟨_, _, _, h⟩ => by
    obtain ⟨y, hy, -⟩ := h.nr; rw [sg_eq hy]; exact hy.1
  σ_id := fun x hx => by
    obtain ⟨_, _, _, h⟩ := Yp_sub hp hx
    obtain ⟨y, hy, -⟩ := h.nr
    rw [sg_eq hy]
    by_contra hne
    have := hy.2.2 x hx rfl (Ne.symm hne)
    rw [sub_self, norm_zero] at this
    exact this.not_ge (norm_nonneg _)
  σ_c := fun x ⟨_, _, _, h⟩ j => by
    obtain ⟨y, hy, -⟩ := h.nr; rw [sg_eq hy]; exact congrFun hy.2.1 j
  σ_diff := fun x hx => by
    obtain ⟨g, hd, he⟩ := sg_loc hp hx
    obtain ⟨L, hL⟩ := sec_hasFDerivAt hd
    exact (hL.differentiableAt.congr_of_eventuallyEq he).differentiableWithinAt
  σ_fib := fun x hx v hv => by
    obtain ⟨g, hd, he⟩ := sg_loc hp hx
    obtain ⟨L, hL⟩ := sec_hasFDerivAt hd
    rw [he.fderiv_eq, hL.fderiv]
    have : bsL v = 0 := funext hv
    simp [this]

/-! ## Gates as rows of one system with everywhere regular zeros -/

open Rect

variable {m : ℕ}

private def more (p : Eqns n m) (q : MvPolynomial (Fin n ⊕ Fin (m+1)) ℚ) :
    Eqns n (m+1) :=
  Fin.cons q (fun i => rename (Sum.map id Fin.succ) (p i))

private def varsAt {K : Type*} (x : Fin n → K) (y : Fin m → K) (t : K) :
    Fin n ⊕ Fin (m+1) → K :=
  Sum.elim x (Fin.cons t y)

private lemma more_solution {K : Type*} [NontriviallyNormedField K] [Algebra ℚ K]
    {p : Eqns n m} {x : Fin n → K} {y : Fin m → K} {t : K}
    (h : Solution p x y) {q : MvPolynomial (Fin n ⊕ Fin (m+1)) ℚ}
    (hq : aeval (varsAt x y t) q = 0)
    (hd : deriv (fun z => aeval (varsAt x y z) q) t ≠ 0) :
    Solution (more p q) x (Fin.cons t y) := by
  let j := Sum.map (@id (Fin n)) (@Fin.succ m)
  let v := varsAt x y t
  have hj : Function.Injective j := Sum.map_injective.mpr
    ⟨Function.injective_id, Fin.succ_injective _⟩
  have hv : v ∘ j = Sum.elim x y := by
    funext i
    cases i <;> simp [v, j, varsAt]
  constructor
  · intro i
    change aeval v _ = 0
    cases i using Fin.cases with
    | zero => exact hq
    | succ i =>
      rw [more, Fin.cons_succ, aeval_rename, hv]
      exact h.1 i
  let A := Matrix.of fun i k => aeval v (pderiv (.inr k) (more p q i))
  have hzero (i : Fin m) : A i.succ 0 = 0 := by
    simp only [A, Matrix.of_apply]
    rw [more, Fin.cons_succ,
      pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hc
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (vars_rename _ _ hc)
    cases z <;> simp at hz
  have hd0 : A 0 0 ≠ 0 := by
    have upd (z : K) : Function.update v (.inr 0) z = varsAt x y z := by
      funext i
      rcases i with i|i
      · simp [v, varsAt]
      · cases i using Fin.cases <;> simp [v, varsAt]
    change aeval v (pderiv (.inr 0) q) ≠ 0
    rw [← (hasDerivAt_aeval_update q v (.inr 0)).deriv]
    simp only [upd]
    exact hd
  have hsub : A.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i k => aeval (Sum.elim x y) (pderiv (.inr k) (p i))) := by
    ext i k
    simp only [Matrix.submatrix_apply, A, Matrix.of_apply, more, Fin.cons_succ]
    rw [show Sum.inr k.succ = j (.inr k) from rfl, pderiv_rename hj, aeval_rename, hv]
  change A.det ≠ 0
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [hzero, hsub, hd0]
  exact h.2

private lemma add_row (S : System n) (f : BoxSpace n → ℝ)
    (hf : ContinuousOn f tile) (q : MvPolynomial (Fin n ⊕ Fin (S.m+1)) ℚ)
    (h : ∀ x ∈ tile, aeval (varsAt x (S.y x) (f x)) q = 0 ∧
      deriv (fun z => aeval (varsAt x (S.y x) z) q) (f x) ≠ 0) :
    ∃ T : System n, S.rows ⊆ T.rows ∧ f ∈ T.rows := by
  let y := fun x => (Fin.cons (f x) (S.y x) : BoxSpace (S.m+1))
  have hc : ContinuousOn y tile := by
    apply continuousOn_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact hf
    | succ i => simpa [y] using continuousOn_pi.mp S.cont i
  refine ⟨⟨_, more S.p q, y, hc,
    fun x hx => more_solution (S.sol x hx) (h x hx).1 (h x hx).2⟩, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, funext fun x => by simp [y]⟩
  · exact ⟨(0 : Fin (S.m+1)), rfl⟩

/-- A gate can be added as a row of a given system. -/
lemma add_gate {f : BoxSpace n → ℝ} (hf : Gate f) (S : System n) :
    ∃ T : System n, S.rows ⊆ T.rows ∧ f ∈ T.rows := by
  induction hf generalizing S with
  | coord i =>
    apply add_row S _ (continuous_apply _).continuousOn (X (.inr 0) - X (.inl i))
    intro x hx
    simp [varsAt]
  | @root f ι _ a _ hc P hs ih =>
    classical
    have grow (s : Finset ι) : ∃ T : System n, S.rows ⊆ T.rows ∧
        ∀ i ∈ s, a i ∈ T.rows := by
      induction s using Finset.induction with
      | empty => exact ⟨S, Subset.rfl, by simp⟩
      | @insert i s _ h =>
        obtain ⟨T, hST, hT⟩ := h
        obtain ⟨U, hTU, hi⟩ := ih i T
        refine ⟨U, hST.trans hTU, ?_⟩
        rw [Finset.forall_mem_insert]
        exact ⟨hi, fun j hj => hTU (hT j hj)⟩
    let := Fintype.ofFinite ι
    obtain ⟨T, hST, hT⟩ := grow Finset.univ
    have row (i : ι) : ∃ j, (fun x => T.y x j) = a i := hT i (Finset.mem_univ _)
    choose j hj using row
    let r := fun i : Option ι => (Sum.inr (i.elim 0 (fun k => (j k).succ)) :
      Fin n ⊕ Fin (T.m+1))
    have e (x) (z) :
        varsAt x (T.y x) z ∘ r = fun i => i.elim z (fun k => a k x) := by
      funext i
      cases i with
      | none => rfl
      | some k => simp [r, varsAt, ← hj k]
    obtain ⟨U, hTU, hU⟩ := add_row T f hc (rename r P) fun x hx => by
      simp only [aeval_rename, e]
      exact hs x hx
    exact ⟨U, hST.trans hTU, hU⟩

/-- Finitely many gates are rows of one system. -/
lemma gates_system {r : ℕ} (f : Fin r → BoxSpace n → ℝ) (hf : ∀ i, Gate (f i)) :
    ∃ S : System n, ∀ i, f i ∈ S.rows := by
  induction r with
  | zero => obtain ⟨S⟩ := System.empty (n := n); exact ⟨S, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨S, hS⟩ := ih (fun i => f i.succ) fun i => hf _
    obtain ⟨T, hT, h0⟩ := add_gate (hf 0) S
    exact ⟨T, fun i => Fin.cases h0 (fun i => hT (hS i)) i⟩

/-- The vertical Jacobian as a polynomial. -/
def Jp (p : Eqns n m) : MvPolynomial (Fin n ⊕ Fin m) ℚ :=
  (Matrix.of fun i j => pderiv (Sum.inr j) (p i)).det

lemma aeval_Jp {K : Type*} [NontriviallyNormedField K] [Algebra ℚ K] (p : Eqns n m) (z : Fin n ⊕ Fin m → K) :
    aeval z (Jp p) = PolyImplicit.jac p z := by
  unfold Jp PolyImplicit.jac
  rw [AlgHom.map_det]
  rfl

/-- The equation `W · J = 1`. -/
private def qW (p : Eqns n m) : MvPolynomial (Fin n ⊕ Fin (m+1)) ℚ :=
  X (.inr 0) * rename (Sum.map id Fin.succ) (Jp p) - 1

private lemma aeval_qW {K : Type*} [NontriviallyNormedField K] [Algebra ℚ K] (p : Eqns n m)
    (x : Fin n → K) (y : Fin m → K) (t : K) :
    aeval (varsAt x y t) (qW p) = t * PolyImplicit.jac p (Sum.elim x y) - 1 := by
  have hv : varsAt x y t ∘ Sum.map (@id (Fin n)) (@Fin.succ m) = Sum.elim x y := by
    funext i
    cases i <;> simp [varsAt]
  rw [qW, map_sub, map_mul, aeval_X, aeval_rename, hv, aeval_Jp, map_one]
  simp [varsAt]

private lemma qW_solution {K : Type*} [NontriviallyNormedField K] [Algebra ℚ K]
    {p : Eqns n m} {x : Fin n → K} {y : Fin m → K} {t : K} (h : Solution p x y)
    (ht : t * PolyImplicit.jac p (Sum.elim x y) = 1) :
    Solution (more p (qW p)) x (Fin.cons t y) := by
  refine more_solution h (by rw [aeval_qW, ht, sub_self]) ?_
  simp only [aeval_qW]
  have : HasDerivAt (fun z => z * PolyImplicit.jac p (Sum.elim x y) - 1)
      (1 * PolyImplicit.jac p (Sum.elim x y)) t := ((hasDerivAt_id t).mul_const _).sub_const _
  rw [this.deriv, one_mul]
  exact h.2

/-- Every system extends to one whose complex zeros are all regular. -/
lemma regular_system (S : System n) : ∃ T : System n, S.rows ⊆ T.rows ∧
    ∀ z : Fin n ⊕ Fin T.m → ℂ, (∀ i, aeval z (T.p i) = 0) → PolyImplicit.jac T.p z ≠ 0 := by
  have hJ : ContinuousOn (fun x => PolyImplicit.jac S.p (Sum.elim x (S.y x))) tile := by
    refine (continuous_jac S.p).comp_continuousOn (continuousOn_pi.mpr ?_)
    rintro (i | i)
    · exact (continuous_apply _).continuousOn
    · exact continuousOn_pi.mp S.cont i
  let f := fun x => (PolyImplicit.jac S.p (Sum.elim x (S.y x)))⁻¹
  let y := fun x => (Fin.cons (f x) (S.y x) : BoxSpace (S.m+1))
  have hc : ContinuousOn y tile := by
    apply continuousOn_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact hJ.inv₀ fun x hx => (S.sol x hx).2
    | succ i => simpa [y] using continuousOn_pi.mp S.cont i
  refine ⟨⟨_, more S.p (qW S.p), y, hc, fun x hx => qW_solution (S.sol x hx)
    (inv_mul_cancel₀ (S.sol x hx).2)⟩, ?_, fun z hz => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, funext fun x => by simp [y]⟩
  · dsimp only at z hz ⊢
    set x := z ∘ Sum.inl
    set w := fun i : Fin S.m => z (.inr i.succ)
    have ez : z = varsAt x w (z (.inr 0)) := by
      funext i
      rcases i with i | i
      · rfl
      · cases i using Fin.cases <;> rfl
    have h0 := hz 0
    rw [ez] at h0
    simp only [more, Fin.cons_zero] at h0
    rw [aeval_qW, sub_eq_zero] at h0
    have hs : ∀ i, aeval (Sum.elim x w) (S.p i) = 0 := by
      intro i
      have := hz i.succ
      simp only [more, Fin.cons_succ, aeval_rename] at this
      have e : Sum.elim x w = z ∘ Sum.map id Fin.succ := by
        funext k
        rcases k with k | k <;> rfl
      rw [e]
      exact this
    have hne : PolyImplicit.jac S.p (Sum.elim x w) ≠ 0 := fun h => by simp [h] at h0
    have := (qW_solution ⟨hs, hne⟩ h0).2
    rw [ez]
    exact this

/-- **Pieces from gates.** Four gates on `[0,1]^n` are `Re U, Im U, Re B, Im B` of a `Piece`. -/
theorem exists_piece (f : Fin 4 → BoxSpace n → ℝ) (hf : ∀ i, Gate (f i)) :
    ∃ p : Piece, ∀ X : ℂ → ℂ, p.int X = ∫ x in cube n,
      X ((f 0 x : ℂ) + Complex.I * f 1 x) * ((f 2 x : ℂ) + Complex.I * f 3 x) := by
  obtain ⟨S, hS⟩ := gates_system f hf
  obtain ⟨T, hT, hreg⟩ := regular_system S
  have hr : ∀ i, ∃ j, (fun x => T.y x j) = f i := fun i => hT (hS i)
  choose j hj using hr
  obtain ⟨y, hy, hye⟩ := T.exists_sa
  have hct : cube n = (tile : Set (BoxSpace n)) := by
    ext x; simp [cube, mem_tile, Pi.le_def, forall_and]
  have hQ : ∀ a b : Fin T.m, QbarCoeffs (X (Fin.natAdd n a) + C Complex.I * X (Fin.natAdd n b) :
      MvPolynomial (Fin (n + T.m)) ℂ) := by
    intro a b s
    have hI : Complex.I ∈ KZ.Qbar := mem_algebraicClosure_iff.mpr
      (.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X', coeff_X']
    refine add_mem ?_ (mul_mem hI ?_) <;> split_ifs <;> first | exact one_mem _ | exact zero_mem _
  refine ⟨{
    n := n
    N := n + T.m
    S := etOfEqns T.p hreg
    q := fun x => Fin.append (fun i => (x i : ℂ)) (fun i => (y x i : ℂ))
    sa_q := by
      refine SA.pi fun i => ?_
      induction i using Fin.addCases with
      | left i => simp only [Fin.append_left]; sadef
      | right i => simp only [Fin.append_right]; sadef
    cont_q := by
      rw [hct]
      refine continuousOn_pi.mpr fun i => ?_
      induction i using Fin.addCases with
      | left i => simp only [Fin.append_left]; fun_prop
      | right i =>
        simp only [Fin.append_right]
        have h1 : ContinuousOn (fun x => y x i) tile :=
          (continuousOn_pi.mp T.cont i).congr fun x hx => by rw [hye hx]
        exact Complex.continuous_ofReal.comp_continuousOn h1
    q_mem := by
      rw [hct]
      intro x hx
      change _ ∈ Yp T.p
      intro i
      rw [bs_append, fb_append]
      have h1 := (T.sol x hx).1 i
      have h2 : Sum.elim (fun i => (x i : ℂ)) (fun i => (y x i : ℂ)) =
          fun k => algebraMap ℝ ℂ (Sum.elim x (T.y x) k) := by
        funext k; rcases k with k | k
        · rfl
        · simp [hye hx]
      rw [h2]
      exact (MvPolynomial.aeval_algebraMap_apply ℂ (Sum.elim x (T.y x)) (T.p i)).trans
        (by rw [h1, map_zero])
    q_c := fun x hx i => Fin.append_left _ _ i
    U := X (Fin.natAdd n (j 0)) + C Complex.I * X (Fin.natAdd n (j 1))
    B := X (Fin.natAdd n (j 2)) + C Complex.I * X (Fin.natAdd n (j 3))
    hU := hQ _ _
    hB := hQ _ _ }, fun X => ?_⟩
  unfold Piece.int
  dsimp only
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have hx' : x ∈ (tile : Set (BoxSpace n)) := hct ▸ hx
  simp [ev, hye hx', ← hj]

end SemialgMoments.PiecesEt

end
