module

public import OAI.NumberTheory.Transcendence.Curves.Basic
public import OAI.NumberTheory.Transcendence.Curves.Integrals.OneForm
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Homotopy.Lifting
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Iterated integrals on complex curves

Via analytic continuation and the initial value problem for iterated integrals.
Reverse chronological convention: the leading letter is integrated **last**.
We only need the definition on spaces with complex curve charts; to keep the
chart existence proof out of types, we specify arbitrary values elsewhere.

* `iteratedIntegral`: a complex number attached to a path class and a list of
  holomorphic 1-forms.
* `iteratedIntegral_deriv`: the key characterization by differentiation.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves
open Analytic

/-- A (not necessarily connected) complex analytic curve. Here we only require
a cover by charts, without any countability or separation hypothesis. -/
class IsAnalyticCurve (C : Type*) [TopologicalSpace C] [Plots C] : Prop where
  charts (x : C) : ∃ e : Chart C ℂ, x ∈ e.source

variable {C : Type*} [TopologicalSpace C] [Plots C]

instance : IsAnalyticCurve ℂ := ⟨fun _ => ⟨RegChart.refl .., mem_univ _⟩⟩

theorem isAnalyticCurve_iff : IsAnalyticCurve C ↔ PureDim C 1 := by
  constructor
  · intro h x
    obtain ⟨e, hx⟩ := h.charts x
    exact (e.hasDim_iff hx).mp (pureDim_complex _)
  · intro h
    constructor
    intro x
    obtain ⟨e, hx⟩ := h x
    obtain ⟨L : Cn 1 ≃L[ℂ] ℂ⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (𝕜 := ℂ) (E := Cn 1) (F := ℂ) (by simp [Cn])
    refine ⟨e.trans (Chart.ofCLE L), ?_⟩
    simpa using hx

namespace IsAnalyticCurve

theorem of_isOpen [h : IsAnalyticCurve C] {U : Set C} (hU : IsOpen U) :
    IsAnalyticCurve U :=
  isAnalyticCurve_iff.mpr ((isAnalyticCurve_iff.mp h).subtype hU)

variable [IsAnalyticCurve C]

/-- Neighborhood basis of charts mapping onto open disks. -/
theorem disk (x : C) {U : Set C} (hU : U ∈ 𝓝 x) :
    ∃ (e : Chart C ℂ) (r : ℝ), x ∈ e.source ∧ e.source ⊆ U ∧
      e.target = Metric.ball (e x) r := by
  obtain ⟨f, hx⟩ := charts x
  have hf : f.target ∩ (f.symm ⁻¹' U) ∈ 𝓝 (f x) := inter_mem
    (f.open_target.mem_nhds (f.map_source hx))
    ((f.symm.continuousAt (f.map_source hx)) (by rwa [f.left_inv hx]))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf
  refine ⟨(f.symm.restr (Metric.ball (f x) r)).symm, r, ?_, ?_, ?_⟩
  · simpa [Metric.isOpen_ball.interior_eq] using And.intro hx hr
  · simp only [RegChart.symm_source, RegChart.restr_target, RegChart.symm_target,
      RegChart.symm_symm, Metric.isOpen_ball.interior_eq]
    rintro y ⟨hy, hfy⟩
    have : f.symm (f y) ∈ U := (h hfy).2
    rwa [f.left_inv hy] at this
  · simp only [RegChart.symm_target, RegChart.restr_source,
      Metric.isOpen_ball.interior_eq]
    exact inter_eq_self_of_subset_right (h.trans inter_subset_left)

theorem locally : LocallyPathConnectedSpace C := by
  refine ⟨fun x => ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩⟩
  · obtain ⟨e, _, hx, hsub, ht⟩ := disk x hU
    refine ⟨e.source, ⟨e.open_source.mem_nhds hx, ?_⟩, hsub⟩
    have he : Convex ℝ e.target := ht ▸ convex_ball ..
    have := (he.isPathConnected ⟨_, e.map_source hx⟩).image' e.symm.regOn.continuousOn
    rw [← show _ = e.source from e.symm.image_source_eq_target]; exact this
  · rintro ⟨_, ⟨h, _⟩, h'⟩
    exact mem_of_superset h h'

end IsAnalyticCurve

theorem chart_const {e : Chart C ℂ} (hc : IsPreconnected e.target)
    {g : C → ℂ}
    (hd : ∀ (p : ℂ → C) z, p z ∈ e.source → HolAt p z →
      HasDerivAt (fun t => g (p t)) 0 z)
    {x y : C} (hx : x ∈ e.source) (hy : y ∈ e.source) :
    g x = g y := by
  have h : ∀ z ∈ e.target, HasDerivAt (fun t => g (e.symm t)) 0 z :=
    fun _ hz => hd _ _ (e.map_target hz) (e.symm_regAt hz)
  have := e.open_target.is_const_of_deriv_eq_zero hc
    (fun _ hz => (h _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (h _ hz).deriv) (e.map_source hx) (e.map_source hy)
  rwa [e.left_inv hx, e.left_inv hy] at this

section

variable [IsAnalyticCurve C] {x : C}




end

namespace Iterated

/-- The word derivatives required by the ODE, evaluated at a plot. -/
def rhs (s : List (OneForm C) → ℂ) (l : List (OneForm C)) (p : ℂ → C) (z : ℂ) : ℂ :=
  match l with
  | [] => 0
  | ω :: t => ω.eval p z * s t

def Solves (g : C → List (OneForm C) → ℂ) (x : C) : Prop :=
  ∀ ⦃p z⦄, p z = x → HolAt p z → ∀ l,
    HasDerivAt (fun t => g (p t) l) (rhs (g x) l p z) z

private theorem disk_solution
    (p : ℂ → C) (B : Set ℂ) (hB : ∃ a r, B = Metric.ball a r) (hp : HolOn p B)
    (z₀ : ℂ) (s : List (OneForm C) → ℂ) :
    ∃ f : ℂ → List (OneForm C) → ℂ, f z₀ = s ∧
      ∀ l z, z ∈ B → HasDerivAt (fun t => f t l) (rhs (f z) l p z) z := by
  let D := {g : ℂ → ℂ // DifferentiableOn ℂ g B}
  have step (g : D) (ω : OneForm C) (c : ℂ) :
      ∃ h : D, h.1 z₀ = c ∧ ∀ z ∈ B, HasDerivAt h.1 (ω.eval p z * g.1 z) z := by
    have hd : DifferentiableOn ℂ (fun z => ω.eval p z * g.1 z) B :=
      (fun z hz =>
        (ω.analytic (hp hz)).differentiableAt.differentiableWithinAt.mul (g.2 z hz))
    obtain ⟨a, r, rfl⟩ := hB
    obtain ⟨h, h₀, hh⟩ := hd.isExactOn_ball.with_val_at z₀ c
    exact ⟨⟨h, fun z hz => (hh z hz).differentiableAt.differentiableWithinAt⟩, h₀, hh⟩
  choose stepFn init der using step
  let f : List (OneForm C) → D := List.rec
    ⟨fun _ => s [], differentiableOn_const _⟩
    (fun ω t g => stepFn g ω (s (ω :: t)))
  refine ⟨fun z l => (f l).1 z, ?_, ?_⟩
  · funext l
    cases l with
    | nil => rfl
    | cons ω t => exact init (f t) ω _
  · rintro (_|⟨ω, t⟩) z hz
    · exact hasDerivAt_const ..
    · exact der (f t) ω _ z hz



def initial : List (OneForm C) → ℂ
  | [] => 1
  | _ :: _ => 0

end Iterated

open Iterated
variable {x y : C}


variable [IsAnalyticCurve C]










section Map

variable {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]


end Map

/-! ## Single integrals -/






end OAI.NumberTheory.Transcendence.Curves
