module

public import Problem26.ThmZ.Meas
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZStatement

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or
algebraic coefficients, `periodRing KR` in place of the ring of periods) of the relevant part of
`Problem26.ThmZ.Meas`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig Problem26.ThmZ Problem26
namespace SemialgMoments.K.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology Set Geo

lemma sa_measurable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : SA kk f) : Measurable f := by
  refine measurable_of_Ioi fun x => ?_
  have h : SA Set.univ (fun y => x < f y) := SA.lt (SA.of_mem (Set.mem_univ x)) hf.to_univ
  exact h.qf.measurableSet

lemma sa_measurable_complex {n : ℕ} {g : (Fin n → ℝ) → ℂ} (hg : SA kk g) : Measurable g := by
  have hre := sa_measurable (SA.re hg)
  have him := sa_measurable (SA.im hg)
  have h : g = fun u => ((g u).re : ℂ) + ((g u).im : ℂ) * Complex.I := by
    funext u; exact (Complex.re_add_im _).symm
  rw [h]
  exact (Complex.measurable_ofReal.comp hre).add
    ((Complex.measurable_ofReal.comp him).mul measurable_const)

lemma sa_measurable_vec {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)} (hf : SA kk f) :
    Measurable f :=
  Measurable.of_eval fun i => sa_measurable ((SA.self.app i).comp hf)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

end SemialgMoments.K.ThmZ
