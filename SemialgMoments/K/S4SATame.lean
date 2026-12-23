module

public import Problem26.S4.SATame
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZCharts

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `Problem26.S4.SATame`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open Set MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence Geo
open_orig OAI.NumberTheory.Transcendence.Rect
open scoped ContDiff

open OAI.NumberTheory.Transcendence
open_orig Problem26.S4 Problem26
namespace SemialgMoments.K.S4

variable {d n N : ℕ}

/-- The class: `SA kk` and continuous on the closed cube. -/
def SAC (d N : ℕ) (Φ : (Fin d → ℝ) → (Fin N → ℝ)) : Prop :=
  SA kk Φ ∧ ContinuousOn Φ (S4.Cube d)

lemma sa_face (i : Fin (n + 1)) {ε : ℝ} (hε : ε ∈ ({0, 1} : Set ℝ)) : SA kk (face i ε) := by
  refine SA.pi_iff.mpr fun k => ?_
  induction k using Fin.succAboveCases i with
  | x =>
    simp only [face, Fin.insertNth_apply_same]
    rcases hε with rfl | rfl <;> sadef
  | p j =>
    simp only [face, Fin.insertNth_apply_succAbove]
    exact SA.self.app j

lemma sa_graph {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (hΦ : SA kk Φ) : SA kk (graph Φ) := by
  refine SA.pi_iff.mpr fun k => ?_
  refine Fin.addCases (fun j => ?_) (fun m => ?_) k
  · simp only [graph, Fin.append_left]
    exact SA.self.app j
  · simp only [graph, Fin.append_right]
    exact hΦ.app m

/-- **Rectilinearisation gives a tame structure.** -/
theorem tame_of_sac {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (h : SAC d N Φ) : Tame Φ := by
  refine ⟨h.2, ?_⟩
  obtain ⟨ι, hfin, τ, hcov, hP⟩ := Rect.complete d (fun m : Fin N => fun x => Φ x m)
    (fun m => h.1.app m)
  have := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := ((isCompact_cube d).image_of_continuousOn h.2).isBounded.exists_norm_le
  have hbd : ∀ k m, ∀ x ∈ (box : Set (BoxSpace d)), |(fun x => Φ x m) (τ k x)| ≤ C := by
    intro k m x hx
    have hx' : τ k x ∈ S4.Cube d := oCube_subset d (hcov.maps k hx)
    have := hC _ ⟨_, hx', rfl⟩
    exact (norm_le_pi_norm (Φ (τ k x)) m).trans this
  choose g hg heq using fun k m => ((hP k).2 m).gate (hbd k m)
  exact ⟨{
    ι := ι
    τ := τ
    ψ := fun k x m => g k m x
    smooth := fun k => (hcov.chart k).smooth.of_le (by simp)
    inj := fun k => (hcov.chart k).inj
    maps := fun k => hcov.maps k
    det_ne := fun k y hy => (hcov.chart k).ne y hy
    disj := hcov.disjoint
    null := ThmZ.null_compl_images hcov
    ψsmooth := fun k => by
      rw [cube_eq_tile]
      exact contDiffOn_pi.mpr fun m => ((hg k m).smooth).of_le (by simp)
    eq := fun k x hx => funext fun m => heq k m hx }⟩

theorem goodClass_sac : GoodClass SAC := by
  refine ⟨fun d N Φ h => tame_of_sac h, fun n N Φ i ε hε h => ⟨h.1.comp (sa_face i hε), ?_⟩,
    fun d N Φ h => ⟨sa_graph h.1, ?_⟩⟩
  · have hε' : ε ∈ Icc (0 : ℝ) 1 := by rcases hε with rfl | rfl <;> simp
    exact h.2.comp (contDiff_face i ε).continuous.continuousOn fun y hy => face_mem_cube hε' hy
  · refine continuousOn_pi.mpr fun k => ?_
    refine Fin.addCases (fun j => ?_) (fun m => ?_) k
    · simp only [graph, Fin.append_left]
      exact (continuous_apply j).continuousOn
    · simp only [graph, Fin.append_right]
      exact (continuous_apply m).comp_continuousOn h.2

/-- **Stokes' theorem for continuous `SA kk` maps of the cube** (all basis forms; paper,
Theorem 11.1). -/
theorem stokesSA {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (hsa : SA kk Φ)
    (hc : ContinuousOn Φ (S4.Cube (n + 1))) {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a)
    (c : Fin n → Fin N) :
    ∫ u in S4.Cube (n + 1), Tint Φ a c u = bdry (Fint Φ a c) := by
  have := stokes_core goodClass_sac n N Φ ⟨hsa, hc⟩ a ha c
  rwa [Bdef, sub_eq_zero] at this

end SemialgMoments.K.S4
