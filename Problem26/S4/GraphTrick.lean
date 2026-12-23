module

public import Problem26.S4.Graph

/-!
# S4: the graph trick (induction on the dimension and on the number of vertical indices)

`stokes_core`: for any class `P` of maps that are tame, closed under facets and under graphs, the
Stokes defect `Bdef Φ a c` vanishes for every `Φ ∈ P`, smooth `a`, and index vector `c`. The
induction is that of Section 11.3 of the paper: `bdef_dd` is Step 2, `bdef_vert_zero` is Step 3 and
`bdef_step` is Step 4.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Problem26.S4

variable {d n m N : ℕ}

/-- A class of maps that is tame, closed under facets (`ε ∈ {0,1}`) and under graphs. -/
def GoodClass (P : (d N : ℕ) → ((Fin d → ℝ) → (Fin N → ℝ)) → Prop) : Prop :=
  (∀ d N Φ, P d N Φ → Tame Φ) ∧
  (∀ n N (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (i : Fin (n + 1)) (ε : ℝ),
    ε ∈ ({0, 1} : Set ℝ) → P (n + 1) N Φ → P n N (Φ ∘ face i ε)) ∧
  (∀ d N Φ, P d N Φ → P d (d + N) (graph Φ))

lemma GoodClass.faceTame {P : (d N : ℕ) → ((Fin d → ℝ) → (Fin N → ℝ)) → Prop} (hP : GoodClass P)
    {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (hΦ : P (n + 1) N Φ) : FaceTame Φ :=
  ⟨hP.1 _ _ _ hΦ, fun i ε hε => hP.1 _ _ _ (hP.2.1 _ _ _ i ε hε hΦ)⟩

open Classical in
/-- Number of vertical indices (not in the range of `h`). -/
def vert (h : Fin d → Fin N) (c : Fin n → Fin N) : ℕ :=
  ∑ r, if c r ∈ Set.range h then 0 else 1

lemma eq_zero_of_forall_le {x : ℂ} {K : ℝ} (h : ∀ δ : ℝ, 0 < δ → ‖x‖ ≤ δ * K) : x = 0 := by
  by_contra hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hK : 0 < K := by
    by_contra hK; push Not at hK
    have := h 1 one_pos; nlinarith
  have := h (‖x‖ / (2 * K)) (by positivity)
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hK.ne'] at this
  linarith

lemma smooth_comp_projc {d : ℕ} {q : (Fin d → ℝ) → ℂ} (hq : ContDiff ℝ ∞ q) (h : Fin d → Fin N) :
    ContDiff ℝ ∞ (fun w : Fin N → ℝ => q (fun j => w (h j))) :=
  hq.comp (projc h).contDiff

variable {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)}

/-- **Base case** of the inner induction: no vertical indices. -/
theorem bdef_vert_zero (hT : FaceTame Φ) {h : Fin (n + 1) → Fin N} (hh : ∀ u j, Φ u (h j) = u j)
    {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) {c : Fin n → Fin N} (hc : vert h c = 0) :
    Bdef Φ a c = 0 := by
  have hmem : ∀ r, c r ∈ Set.range h := by
    intro r
    by_contra hr
    have : (if c r ∈ Set.range h then 0 else 1) ≤ vert h c :=
      Finset.single_le_sum (f := fun r => if c r ∈ Set.range h then 0 else 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    simp [hr, hc] at this
  choose σ hσ using hmem
  have hcσ : c = h ∘ σ := funext fun r => (hσ r).symm
  subst hcσ
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  obtain ⟨M, -, hM⟩ := hT.bdef_bound (h ∘ σ)
  refine eq_zero_of_forall_le (K := M) fun ε hε => ?_
  obtain ⟨q, hq, hqa⟩ := exists_smooth_near_complex (ha.continuous.comp_continuousOn hT.1.1) hε
  have hq' := smooth_comp_projc hq h
  have hq1 : ContDiff ℝ 1 (fun w : Fin N → ℝ => q (fun j => w (h j))) := hq'.of_le (by simp)
  have hsplit : Bdef Φ a (h ∘ σ) = Bdef Φ (fun x => a x + (-1 : ℂ) * q (fun j => x (h j))) (h ∘ σ) +
      Bdef Φ (fun w => q (fun j => w (h j))) (h ∘ σ) := by
    have e : a = fun x => (a x + (-1 : ℂ) * q (fun j => x (h j))) + q (fun j => x (h j)) := by
      funext x; ring
    conv_lhs => rw [e]
    exact bdef_add hT (ha1.add (contDiff_const.mul hq1)) hq1 (h ∘ σ)
  rw [hsplit, bdef_base hT hh hq σ, add_zero]
  refine (hM _ (ha1.add (contDiff_const.mul hq1)) ε ?_).trans_eq (mul_comm _ _)
  rintro _ ⟨u, hu, rfl⟩
  have : (fun j => Φ u (h j)) = u := funext (hh u)
  simp only [this, neg_one_mul, ← sub_eq_add_neg]
  exact hqa u hu


lemma dsmooth {b : (Fin N → ℝ) → ℂ} (hb : ContDiff ℝ ∞ b) (v : Fin N → ℝ) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ b x v) :=
  (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma cons_comp_swap (l : Fin N) (c : Fin n → Fin N) (r₁ r₀ : Fin n) :
    (Fin.cons l (c ∘ Equiv.swap r₁ r₀) : Fin (n + 1) → Fin N) =
      (Fin.cons l c) ∘ Equiv.swap r₁.succ r₀.succ := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero r₁).symm (Fin.succ_ne_zero r₀).symm]
  · simp only [Function.comp_apply, Fin.cons_succ, Equiv.swap_apply_def, Fin.succ_inj]
    split_ifs <;> simp

lemma sign_swap_succ (a b : Fin n) :
    Equiv.Perm.sign (Equiv.swap a.succ b.succ) = Equiv.Perm.sign (Equiv.swap a b) := by
  simp [Equiv.Perm.sign_swap', Fin.succ_inj]

lemma bdef_swap (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (a : (Fin N → ℝ) → ℂ) (c : Fin n → Fin N)
    (r₁ r₀ : Fin n) :
    Bdef Φ a (c ∘ Equiv.swap r₁ r₀) =
      (((Equiv.Perm.sign (Equiv.swap r₁ r₀) : ℝ)) : ℂ) * Bdef Φ a c := by
  set s : ℂ := (((Equiv.Perm.sign (Equiv.swap r₁ r₀) : ℝ)) : ℂ)
  have hT : ∀ u, Tint Φ a (c ∘ Equiv.swap r₁ r₀) u = s * Tint Φ a c u := by
    intro u
    simp only [Tint, Finset.mul_sum, cons_comp_swap, J_perm, sign_swap_succ, s]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  have hF : Fint Φ a (c ∘ Equiv.swap r₁ r₀) = fun i ε y => s * Fint Φ a c i ε y := by
    funext i ε y
    simp only [Fint, J_perm, s]
    push_cast; ring
  simp only [Bdef, hT, integral_const_mul, hF, bdry_const_mul, mul_sub]

variable {P : (d N : ℕ) → ((Fin d → ℝ) → (Fin N → ℝ)) → Prop}

/-- `(★)`: the Stokes defect vanishes on exact forms `d(b · dw_{c'})` (induction on dimension). -/
theorem bdef_dd (hP : GoodClass P) {Φ : (Fin (m + 2) → ℝ) → (Fin N → ℝ)} (hΦ : P (m + 2) N Φ)
    (IH : ∀ N' (Ψ : (Fin (m + 1) → ℝ) → (Fin N' → ℝ)), P (m + 1) N' Ψ →
      ∀ b, ContDiff ℝ ∞ b → ∀ c', Bdef Ψ b c' = 0)
    {b : (Fin N → ℝ) → ℂ} (hb : ContDiff ℝ ∞ b) (c' : Fin m → Fin N) :
    ∑ l, Bdef Φ (fun x => fderiv ℝ b x (Pi.single l 1)) (Fin.cons l c') = 0 := by
  have hT := hP.faceTame hΦ
  have hd1 : ∀ l : Fin N, ContDiff ℝ 1 (fun x => fderiv ℝ b x (Pi.single l 1)) :=
    fun l => (dsmooth hb _).of_le (by simp)
  simp only [Bdef]
  rw [Finset.sum_sub_distrib, ← integral_finsetSum _ fun l _ =>
    hT.1.2.some.integrableOn_tint hT.1.1 (hd1 l) _]
  have h1 : ∀ u, ∑ l, Tint Φ (fun x => fderiv ℝ b x (Pi.single l 1)) (Fin.cons l c') u = 0 :=
    tint_hess (hb.of_le (by simp)) Φ c'
  simp only [h1, integral_zero, zero_sub, neg_eq_zero]
  rw [← bdry_sum Finset.univ fun l _ i ε hε => integrableOn_fint (hT.2 i ε hε) (hd1 l).continuous _]
  have h2 : (fun i ε y => ∑ l, Fint Φ (fun x => fderiv ℝ b x (Pi.single l 1)) (Fin.cons l c') i ε y) =
      fun i ε y => Tint (Φ ∘ face i ε) b c' y := by
    funext i ε y; rfl
  rw [h2]
  have h3 : ∀ i : Fin (m + 2), ∀ ε ∈ ({0, 1} : Set ℝ),
      ∫ y in Cube (m + 1), Tint (Φ ∘ face i ε) b c' y = bdry (Fint (Φ ∘ face i ε) b c') := by
    intro i ε hε
    have := IH N _ (hP.2.1 _ _ _ i ε hε hΦ) b hb c'
    rw [Bdef, sub_eq_zero] at this
    exact this
  simp only [bdry]
  rw [← corner (fun κ => ∫ z in Cube m, b (Φ (κ z)) * (J (Φ ∘ κ) c' z : ℂ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h3 i 1 (by simp), h3 i 0 (by simp)]
  rfl

open Classical in
lemma vert_cons (h : Fin d → Fin N) (l : Fin N) (c : Fin n → Fin N) :
    vert h (Fin.cons l c : Fin (n + 1) → Fin N) = (if l ∈ Set.range h then 0 else 1) + vert h c := by
  simp only [vert, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma vert_swap (h : Fin d → Fin N) (c : Fin n → Fin N) (r₁ r₀ : Fin n) :
    vert h (c ∘ Equiv.swap r₁ r₀) = vert h c := by
  unfold vert
  exact Equiv.sum_comp (Equiv.swap r₁ r₀) (fun r => if c r ∈ Set.range h then 0 else 1)

/-- **Inductive step** in the number of vertical indices. -/
theorem bdef_step (hP : GoodClass P) {Φ : (Fin (m + 2) → ℝ) → (Fin N → ℝ)} (hΦ : P (m + 2) N Φ)
    {h : Fin (m + 2) → Fin N} (hh : ∀ u j, Φ u (h j) = u j)
    (IH : ∀ N' (Ψ : (Fin (m + 1) → ℝ) → (Fin N' → ℝ)), P (m + 1) N' Ψ →
      ∀ b, ContDiff ℝ ∞ b → ∀ c', Bdef Ψ b c' = 0)
    (r : ℕ) (IHr : ∀ a : (Fin N → ℝ) → ℂ, ContDiff ℝ ∞ a → ∀ c : Fin (m + 1) → Fin N,
      vert h c ≤ r → Bdef Φ a c = 0)
    (a : (Fin N → ℝ) → ℂ) (ha : ContDiff ℝ ∞ a) (c : Fin (m + 1) → Fin N)
    (hc : vert h c ≤ r + 1) : Bdef Φ a c = 0 := by
  by_cases hr : vert h c ≤ r
  · exact IHr a ha c hr
  have hT := hP.faceTame hΦ
  -- the case of a vertical first index
  have key : ∀ (v : Fin N) (c' : Fin m → Fin N), v ∉ Set.range h → vert h c' ≤ r →
      Bdef Φ a (Fin.cons v c') = 0 := by
    intro v c' hv hc'
    have hda : ∀ l : Fin N, ContinuousOn (fun x => fderiv ℝ a x (Pi.single l 1)) (Φ '' Cube (m + 2)) :=
      fun l => (dsmooth ha _).continuous.continuousOn
    have hK : IsCompact (Φ '' Cube (m + 2)) := (isCompact_cube _).image_of_continuousOn hT.1.1
    choose S hS using fun l => hK.exists_bound_of_continuousOn (hda l)
    choose M hM0 hM using fun l => hT.bdef_bound (Fin.cons l c')
    refine eq_zero_of_forall_le (K := ∑ l, M l * S l) fun δ hδ => ?_
    have hcoord : ContinuousOn (fun u => Φ u v) (Cube (m + 2)) :=
      (continuous_apply v).comp_continuousOn hT.1.1
    obtain ⟨p, hp, hpΦ⟩ := exists_smooth_near hcoord hδ
    set pt : (Fin N → ℝ) → ℝ := fun w => p (fun j => w (h j)) with hpt_def
    have hpt : ContDiff ℝ ∞ pt := hp.comp (projc h).contDiff
    set g : (Fin N → ℝ) → ℝ := fun w => w v - pt w with hg_def
    have hg : ContDiff ℝ ∞ g := (contDiff_apply ℝ ℝ v).sub hpt
    set b : (Fin N → ℝ) → ℂ := fun w => (g w : ℂ) * a w with hb_def
    have hgC : ContDiff ℝ ∞ (fun w => (g w : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have hb : ContDiff ℝ ∞ b := hgC.mul ha
    have hptd : ∀ l : Fin N, ContDiff ℝ ∞ (fun x => fderiv ℝ pt x (Pi.single l 1)) :=
      fun l => (hpt.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hgd : ∀ x, DifferentiableAt ℝ g x := fun x => hg.differentiable (by simp) x
    have had : ∀ x, DifferentiableAt ℝ a x := fun x => ha.differentiable (by simp) x
    -- the product rule
    have hdb : ∀ l, (fun x => fderiv ℝ b x (Pi.single l 1)) = fun x =>
        (((Pi.single l (1 : ℝ) : Fin N → ℝ) v) : ℂ) * a x +
          ((-1 : ℂ) * (((fderiv ℝ pt x (Pi.single l 1) : ℝ) : ℂ) * a x) +
            (g x : ℂ) * fderiv ℝ a x (Pi.single l 1)) := by
      intro l; funext x
      have h1 : HasFDerivAt (fun w => (g w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (hgd x).hasFDerivAt
      have h2 : HasFDerivAt b _ x := h1.mul (had x).hasFDerivAt
      rw [h2.fderiv]
      have h3 : fderiv ℝ g x (Pi.single l 1) = (Pi.single l (1 : ℝ) : Fin N → ℝ) v - fderiv ℝ pt x (Pi.single l 1) := by
        have hs : HasFDerivAt g ((ContinuousLinearMap.proj v) - fderiv ℝ pt x) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) v).hasFDerivAt.sub
            ((hpt.differentiable (by simp)) x).hasFDerivAt
        rw [hs.fderiv]
        simp
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, h3, smul_eq_mul]
      push_cast; ring
    have hA1 : ∀ l : Fin N, ContDiff ℝ 1 (fun x => (((Pi.single l (1 : ℝ) : Fin N → ℝ) v) : ℂ) * a x) :=
      fun l => (contDiff_const.mul ha).of_le (by simp)
    have hB2 : ∀ l : Fin N, ContDiff ℝ ∞ (fun x => ((fderiv ℝ pt x (Pi.single l 1) : ℝ) : ℂ) * a x) :=
      fun l => (Complex.ofRealCLM.contDiff.comp (hptd l)).mul ha
    have hA3 : ∀ l : Fin N, ContDiff ℝ 1 (fun x => (g x : ℂ) * fderiv ℝ a x (Pi.single l 1)) :=
      fun l => (hgC.mul (dsmooth ha _)).of_le (by simp)
    have hB2z : ∀ l : Fin N,
        Bdef Φ (fun x => ((fderiv ℝ pt x (Pi.single l 1) : ℝ) : ℂ) * a x) (Fin.cons l c') = 0 := by
      intro l
      by_cases hl : l ∈ Set.range h
      · exact IHr _ (hB2 l) _ (by rw [vert_cons, if_pos hl, zero_add]; exact hc')
      · have hz : (fun x => ((fderiv ℝ pt x (Pi.single l 1) : ℝ) : ℂ) * a x) = fun _ => 0 := by
          funext x
          have : fderiv ℝ pt x (Pi.single l 1) = 0 := by
            rw [hpt_def, show (fun w : Fin N → ℝ => p (fun j => w (h j))) = p ∘ projc h from rfl,
              fderiv_comp _ ((hp.differentiable (by simp)) _) (projc h).differentiableAt,
              (projc h).fderiv, ContinuousLinearMap.comp_apply]
            have : projc h (Pi.single l 1) = 0 := by
              funext j
              change (Pi.single l (1 : ℝ) : Fin N → ℝ) (h j) = 0
              rw [Pi.single_apply, if_neg (fun e => hl ⟨j, e⟩)]
            rw [this, map_zero]
          simp [this]
        rw [hz, bdef_zero]
    have hstar := bdef_dd hP hΦ IH hb c'
    simp only [hdb] at hstar
    have hexp : ∀ l, Bdef Φ (fun x => (((Pi.single l (1 : ℝ) : Fin N → ℝ) v) : ℂ) * a x +
          ((-1 : ℂ) * (((fderiv ℝ pt x (Pi.single l 1) : ℝ) : ℂ) * a x) +
            (g x : ℂ) * fderiv ℝ a x (Pi.single l 1))) (Fin.cons l c') =
        (((Pi.single l (1 : ℝ) : Fin N → ℝ) v) : ℂ) * Bdef Φ a (Fin.cons l c') +
          Bdef Φ (fun x => (g x : ℂ) * fderiv ℝ a x (Pi.single l 1)) (Fin.cons l c') := by
      intro l
      rw [bdef_add hT (hA1 l) ((contDiff_const.mul ((hB2 l).of_le (by simp))).add (hA3 l)),
        bdef_add hT (contDiff_const.mul ((hB2 l).of_le (by simp))) (hA3 l),
        bdef_const_mul _ (ha.of_le (by simp)), bdef_const_mul _ ((hB2 l).of_le (by simp)), hB2z l]
      ring
    simp only [hexp, Finset.sum_add_distrib] at hstar
    have hsum1 : ∑ l, (((Pi.single l (1 : ℝ) : Fin N → ℝ) v) : ℂ) * Bdef Φ a (Fin.cons l c') =
        Bdef Φ a (Fin.cons v c') := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro l _ hl
        simp [Pi.single_apply, Ne.symm hl]
      · simp
    rw [hsum1, add_eq_zero_iff_eq_neg] at hstar
    rw [hstar, norm_neg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have := hM l _ (hA3 l) (δ * S l) ?_
    · linarith
    rintro _ ⟨u, hu, rfl⟩
    have hgu : g (Φ u) = Φ u v - p u := by
      simp only [hg_def, hpt_def]
      rw [show (fun j => Φ u (h j)) = u from funext (hh u)]
    rw [norm_mul, Complex.norm_real, hgu]
    exact mul_le_mul (hpΦ u hu) (hS l _ ⟨u, hu, rfl⟩) (norm_nonneg _) hδ.le
  -- reduce to a vertical first index by a transposition
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, c r₀ ∉ Set.range h := by
    by_contra hcon
    push Not at hcon
    apply hr
    have : vert h c = 0 := by simp [vert, hcon]
    omega
  have hc₁ := vert_swap h c 0 r₀
  have h₁ : Bdef Φ a (c ∘ Equiv.swap 0 r₀) = 0 := by
    rw [← Fin.cons_self_tail (c ∘ Equiv.swap 0 r₀)]
    refine key _ _ (by simpa using hr₀) ?_
    have := vert_cons h ((c ∘ Equiv.swap 0 r₀) 0) (Fin.tail (c ∘ Equiv.swap 0 r₀))
    rw [Fin.cons_self_tail, hc₁, if_neg (by simpa using hr₀)] at this
    omega
  rw [bdef_swap] at h₁
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (0 : Fin (m + 1)) r₀)) with e | e <;>
    · rw [e] at h₁; simpa using h₁

lemma graph_castAdd {d : ℕ} (Φ : (Fin d → ℝ) → (Fin N → ℝ)) (u : Fin d → ℝ) (j : Fin d) :
    graph Φ u (Fin.castAdd N j) = u j := by
  simp [graph, Fin.append_left]

/-- **Stokes for a good class** (all dimensions): the defect vanishes. -/
theorem stokes_core (hP : GoodClass P) (n : ℕ) :
    ∀ N (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)), P (n + 1) N Φ →
      ∀ a : (Fin N → ℝ) → ℂ, ContDiff ℝ ∞ a → ∀ c, Bdef Φ a c = 0 := by
  induction n with
  | zero =>
    intro N Φ hΦ a ha c
    rw [← bdef_graph (ha.of_le (by simp)) c]
    refine bdef_vert_zero (hP.faceTame (hP.2.2 _ _ _ hΦ)) (h := Fin.castAdd N)
      (graph_castAdd Φ) (ha.comp (dropL 1).contDiff) ?_
    simp [vert]
  | succ m ih =>
    intro N Φ hΦ a ha c
    rw [← bdef_graph (ha.of_le (by simp)) c]
    have hG := hP.2.2 _ _ _ hΦ
    have key : ∀ r, ∀ a' : (Fin (m + 2 + N) → ℝ) → ℂ, ContDiff ℝ ∞ a' →
        ∀ c' : Fin (m + 1) → Fin (m + 2 + N), vert (Fin.castAdd N) c' ≤ r → Bdef (graph Φ) a' c' = 0 := by
      intro r
      induction r with
      | zero =>
        intro a' ha' c' hc'
        exact bdef_vert_zero (hP.faceTame hG) (graph_castAdd Φ) ha' (Nat.le_zero.mp hc')
      | succ r ihr =>
        intro a' ha' c' hc'
        exact bdef_step hP hG (graph_castAdd Φ) ih r ihr a' ha' c' hc'
    exact key _ _ (ha.comp (dropL (m + 2)).contDiff) _ le_rfl

end Problem26.S4
