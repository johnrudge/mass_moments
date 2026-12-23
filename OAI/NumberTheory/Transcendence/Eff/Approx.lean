module

public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffBasic
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

/-!
# Approximation

For working with computable reals, etc., uniform in input data. We use
semialgebraic geometry extensively, reducing approximation results
to ordinary continuity lemmas—even just continuity at a point, say!
See `Eff.Core`, `Eff.Tactic`, `Geo.SA.EffBasic` for context.

`apx x` is a task on points in a topological space with the
semialgebraic description API (`SACode`). It asks for an algorithm
describing predicates Pₙ, all true at x, which pinpoint x in the sense
that eventually they are supported on any given neighborhood of x.

* For real and complex numbers, equivalent to providing
  rational approximations of arbitrarily small error (`approxR`, `approxC`).
* Effective transport along semialgebraic maps continuous at x;
  even via semialgebraic relations.
* Semidecision for membership in semialgebraic open sets.
* Finite products.
* Various arithmetic operations; rounding.

These lemmas are for working with effective approximations; the
numbers being approximated need not be algebraic. Also note that no
claim is made about an effective rate for the sequence of predicates:
the ability to recognize various containment relations makes it unnecessary.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Effective
open Filter Topology

def Pinpoints {X : Type*} [TopologicalSpace X] (x : X) (p : ℕ → X → Prop) : Prop :=
  (∀ n, p n x) ∧ ∀ s ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y, p n y → y ∈ s

noncomputable def apx {X : Type} [SACode X] [TopologicalSpace X] (x : X) :=
  SOME p, ensureE (Pinpoints x p) (INPUT n, esa (p n))

local macro "SP " xs:ident+ ", " t:term : term => do
  xs.foldrM (init := t) fun x t =>
    `(ECODE $x, ALL [TopologicalSpace $x], $t)

namespace apx

variable [ESABase]

/-- From an exact semialgebraic description. -/
@[effect low] theorem exactPt :
    Can (SP X, saEq X ⟶ₑ ALL x : X, esaC x ⟶ₑ apx x) := by
  eff_intro' X x
  eff_use fun _ y => y = x
  eff_split
  · esa_eff
  · exact ⟨fun _ => rfl, fun _ hs =>
      Eventually.of_forall fun _ => by rintro _ rfl; exact mem_of_mem_nhds hs⟩

/-- Semidecide any semialgebraic predicate that is open at x. -/
theorem semi_pred :
    Can (SP X, saQuant X ⟶ₑ ALL x : X, apx x ⟶ₑ
      SAINPUT P : X → Prop, ALL _ : (P x → ∀ᶠ y in 𝓝 x, P y), semi (P x)) := by
  eff_intro' X x +a P h
  eff_obtain p hp := a
  eff_semi_via ∃ n, ∀ y, p n y → P y
  · eff_apply can_semi_of_test
    eff_intro n
    eff_apply esa.decide
    esa_eff
  · exact ⟨fun ⟨n, hn⟩ => hn x (hp.1 n),
      fun hP => (hp.2 {y | P y} (h hP)).exists⟩

theorem via_rel :
    Can (SP X Y, saQuant X ⟶ₑ ALL (x : X) (y : Y),
      SAINPUT R : X × Y → Prop,
      ALL (_ : R (x,y)) (_ : ∀ s ∈ 𝓝 y, ∀ᶠ u in 𝓝 x, ∀ v, R (u,v) → v ∈ s),
        apx x ⟶ₑ apx y) := by
  eff_intro' X Y x y R h hR +a
  eff_obtain p hp := a
  eff_use fun n v => ∃ u, p n u ∧ R (u,v)
  eff_split
  · esa_eff
  refine ⟨fun n => ⟨x, hp.1 n, h⟩, fun s hs => ?_⟩
  filter_upwards [hp.2 {u | ∀ v, R (u,v) → v ∈ s} (hR s hs)]
    with n hn
  rintro v ⟨u, hu, huv⟩
  exact hn u hu v huv

/-- Transport along a semialgebraic map continuous at the point. -/
theorem map :
    Can (SP X Y, ALL (f : X → Y) (x : X) (_ : ContinuousAt f x),
      saQuant X ⟶ₑ saEq Y ⟶ₑ esa f ⟶ₑ apx x ⟶ₑ apx (f x)) := by
  eff_intro' X Y f x hf
  eff_apply via_rel X Y x (f x) (fun z => f z.1 = z.2) rfl _
  · intro s hs
    filter_upwards [hf hs] with u hu
    rintro _ rfl
    exact hu
  · eff
  · esa_eff
  · eff

end apx

/-- Apply `apx.map`, leaving goals: continuity at x; saQuant, saEq, esa, apx. -/
macro &"apx_map " f:term:max ppSpace x:term:max : tactic =>
  `(tactic| eff_apply apx.map _ _ ($f) ($x) _)

/-- To verify the shrinking condition, it suffices that every
sequence satisfying the predicates converges. -/
theorem pinpoints_of_seq {X : Type*} [TopologicalSpace X] {x : X}
    {p : ℕ → X → Prop} (h : ∀ n, p n x)
    (lim : ∀ f : ℕ → X, (∀ n, p n (f n)) → Tendsto f atTop (𝓝 x)) :
    Pinpoints x p := by
  refine ⟨h, fun s hs => ?_⟩
  have sel (n : ℕ) : ∃ z, p n z ∧ (z ∈ s → ∀ y, p n y → y ∈ s) := by
    by_cases good : ∀ y, p n y → y ∈ s
    · exact ⟨x,h n,fun _ => good⟩
    push Not at good
    obtain ⟨y,hy,hn⟩ := good
    exact ⟨y,hy,fun hy => (hn hy).elim⟩
  choose f hf hfs using sel
  filter_upwards [lim f hf hs] with n hn using hfs n hn

theorem Pinpoints.tendsto {X : Type*} [TopologicalSpace X] {x : X}
    {p : ℕ → X → Prop} (h : Pinpoints x p)
    {f : ℕ → X} (hf : ∀ n, p n (f n)) :
    Tendsto f atTop (𝓝 x) := by
  intro s hs
  change ∀ᶠ n in atTop, f n ∈ s
  filter_upwards [h.2 s hs] with n hn using hn _ (hf n)

namespace apx
variable [ESABase]

@[effect] theorem pair :
    Can (SP X Y, ALL (x : X) (y : Y),
      apx x ⟶ₑ apx y ⟶ₑ apx (x,y)) := by
  eff_intro' X Y x y +a +b
  eff_obtain p hp := a
  eff_obtain q hq := b
  eff_use fun n z => p n z.1 ∧ q n z.2
  eff_split
  · esa_eff
  refine pinpoints_of_seq (fun n => ⟨hp.1 n, hq.1 n⟩) fun f hf => ?_
  have hx : Tendsto (fun n => (f n).1) atTop (𝓝 x) := hp.tendsto (fun n => (hf n).1)
  have hy : Tendsto (fun n => (f n).2) atTop (𝓝 y) := hq.tendsto (fun n => (hf n).2)
  exact hx.prodMk_nhds hy

@[effect] theorem fst :
    Can (SP X Y, saEq X ⟶ₑ saQuant (X × Y) ⟶ₑ
      ALL z : X × Y, apx z ⟶ₑ apx z.1) := by
  eff_intro' X Y z
  apx_map Prod.fst z
  · fun_prop
  all_goals esa_eff

@[effect] theorem snd :
    Can (SP X Y, saEq Y ⟶ₑ saQuant (X × Y) ⟶ₑ
      ALL z : X × Y, apx z ⟶ₑ apx z.2) := by
  eff_intro' X Y z
  apx_map Prod.snd z
  · fun_prop
  all_goals esa_eff


theorem eval :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type) [∀ i, SACode (X i)]
      [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i),
      saQuant (∀ i, X i) ⟶ₑ apx f ⟶ₑ INPUT i, saEq (X i) ⟶ₑ apx (f i)) := by
  eff_intro' ι X f i
  apx_map (fun g : ∀ i, X i => g i) f
  · exact (continuous_apply _).continuousAt
  all_goals esa_eff

@[effect] theorem subtype :
    Can (SP X, ALL (P : X → Prop) (x : X) (h : P x),
      apx x ⟶ₑ apx (⟨x,h⟩ : Subtype P)) := by
  eff_intro' X P x hx +a
  eff_obtain p hp := a
  eff_use fun n y => p n y.val
  eff_split
  · esa_eff
  refine pinpoints_of_seq hp.1 fun f hf => ?_
  exact tendsto_subtype_rng.mpr (hp.tendsto hf)

@[effect] theorem val :
    Can (SP X, ALL (P : X → Prop) (x : Subtype P),
      saEq X ⟶ₑ saQuant (Subtype P) ⟶ₑ apx x ⟶ₑ apx x.val) := by
  eff_intro' X P x
  apx_map Subtype.val x
  · fun_prop
  all_goals esa_eff

/-! ## Real/complex bridge -/




@[effect] theorem mk_complex :
    Can (ALL x y, apx x ⟶ₑ apx y ⟶ₑ apx (⟨x,y⟩ : ℂ)) := by
  eff_intro' x y
  apx_map (fun z : ℝ × ℝ => (⟨z.1,z.2⟩ : ℂ)) (x,y)
  · simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  all_goals esa_eff

@[effect] theorem re :
    Can (ALL z : ℂ, apx z ⟶ₑ apx z.re) := by
  eff_intro' z
  apx_map Complex.re z
  · fun_prop
  all_goals esa_eff

@[effect] theorem im :
    Can (ALL z : ℂ, apx z ⟶ₑ apx z.im) := by
  eff_intro' z
  apx_map Complex.im z
  · fun_prop
  all_goals esa_eff



/-! ## Semidecision -/

theorem semi_ne :
    Can (SP X, ALL [T2Space X], saQuant X ⟶ₑ saEq X ⟶ₑ
      ALL x y : X, apx x ⟶ₑ apx y ⟶ₑ semi (x ≠ y)) := by
  eff_intro' X x y
  eff_apply semi_pred (X × X) (x,y) (fun z => z.1 ≠ z.2) _
  · exact fun h => isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds h
  all_goals esa_eff

@[effect] theorem semi_ne_real :
    Can (ALL x y : ℝ, apx x ⟶ₑ apx y ⟶ₑ semi (x ≠ y)) := by
  eff_apply semi_ne ℝ eff_arrow eff_arrow eff_stop
  all_goals eff

@[effect] theorem semi_ne_complex :
    Can (ALL x y : ℂ, apx x ⟶ₑ apx y ⟶ₑ semi (x ≠ y)) := by
  eff_apply semi_ne ℂ eff_arrow eff_arrow eff_stop
  all_goals eff

@[effect] theorem semi_lt_real :
    Can (ALL x y : ℝ, apx x ⟶ₑ apx y ⟶ₑ semi (x < y)) := by
  eff_intro' x y
  eff_apply semi_pred (ℝ × ℝ) (x,y) (fun z => z.1 < z.2) _
  · exact fun h => isOpen_lt continuous_fst continuous_snd |>.mem_nhds h
  all_goals esa_eff

/-! ## Arithmetic -/













@[effect] protected theorem ofReal :
    Can (ALL (x : ℝ), apx x ⟶ₑ apx ((x : ℂ))) := by
  eff_intro' x
  apx_map (fun x : ℝ => (x : ℂ)) x
  · fun_prop
  all_goals esa_eff






/-! ## Rounding -/




/-! ## Polynomials -/

local macro "SPALG " s:ident ", " t:term : term =>
  `(SP $s, ALL [Semiring $s] [ContinuousAdd $s] [ContinuousMul $s],
    saQuant $s ⟶ₑ saEq $s ⟶ₑ saAdd $s ⟶ₑ saMul $s ⟶ₑ $t)

section
open Polynomial



end

section
open MvPolynomial

local macro "SPMV " s:ident r:ident i:ident ", " t:term : term =>
  `(SP $s, ALL [CommSemiring $s] [ContinuousAdd $s] [ContinuousMul $s]
      ($r:ident : Type*) [CommSemiring $r] [ERep $r] ($i:ident : Type*) [ERep $i],
    saQuant $s ⟶ₑ saEq $s ⟶ₑ saAdd $s ⟶ₑ saMul $s ⟶ₑ $t)



end

end apx
end OAI.NumberTheory.Transcendence.Effective
