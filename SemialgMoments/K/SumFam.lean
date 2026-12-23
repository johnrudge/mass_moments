module

public import SemialgMoments.SumFam
public import SemialgMoments.K.Base
public import SemialgMoments.K.ThmZMeas

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `SemialgMoments.SumFam`. -/

open MeasureTheory Set
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

namespace SemialgMoments.K

/-- **The combination lemma.** -/
theorem sumFam {r : ℕ} (N : Fin r → ℕ) (f g : ∀ i, (Fin (N i) → ℝ) → ℂ)
    (hf : ∀ i, Geo.SA kk (f i)) (hg : ∀ i, Geo.SA kk (g i)) :
    ∃ (M : ℕ) (F G : (Fin M → ℝ) → ℂ), Geo.SA kk F ∧ Geo.SA kk G ∧
      (∀ Φ : ℂ → ℂ, (∀ i, Integrable (fun x => Φ (f i x) * g i x)) →
        Integrable (fun u => Φ (F u) * G u) ∧
          ∫ u, Φ (F u) * G u = ∑ i, ∫ x, Φ (f i x) * g i x) ∧
      ∀ u, G u ≠ 0 → ∃ i x, g i x ≠ 0 ∧ F u = f i x := by
  classical
  obtain ⟨M₀, hM⟩ : ∃ M₀, ∀ i, N i ≤ M₀ :=
    ⟨Finset.univ.sup N, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  let e : ∀ i, Fin (N i) ⊕ Fin (M₀ - N i + 1) ≃ Fin (M₀ + 1) := fun i =>
    finSumFinEquiv.trans (finCongr (by have := hM i; omega))
  have he : ∀ i, e i (.inr (Fin.last _)) = Fin.last M₀ := fun i => by
    have := hM i
    apply Fin.ext
    simp [e]
    omega
  let b : ∀ i : Fin r, Fin (M₀ - N i + 1) → ℝ := fun i j =>
    if j = Fin.last _ then ((i : ℕ) : ℝ) else 0
  let π₁ : ∀ i, (Fin (M₀ + 1) → ℝ) → Fin (N i) → ℝ := fun i u j => u (e i (.inl j))
  let S : Fin r → (Fin (M₀ + 1) → ℝ) → Prop := fun i u => (fun j => u (e i (.inr j))) ∈ ucube (b i)
  have hS : ∀ i u, S i u → ((i : ℕ) : ℝ) < u (Fin.last _) ∧ u (Fin.last _) < (i : ℕ) + 1 := by
    intro i u h
    have := h (Fin.last _) trivial
    simpa [he, b] using this
  have hdis : ∀ i j u, S i u → S j u → i = j := by
    intro i j u hi hj
    have h1 := hS i u hi
    have h2 := hS j u hj
    have a1 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1.1.trans h2.2
    have a2 : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2.1.trans h1.2
    exact Fin.ext (by omega)
  have hSsa : ∀ i, Geo.SA kk (S i) := by
    intro i
    have hb : ∀ j, Geo.SA kk (fun _ : Fin (M₀ + 1) → ℝ => b i j) := fun j =>
      Geo.SA.const (Geo.SA.real_alg (by
        simp only [b]; split
        · exact isAlgebraic_natCast _
        · exact isAlgebraic_zero))
    have : Geo.SA kk (fun u : Fin (M₀ + 1) → ℝ => ∀ j, b i j < u (e i (.inr j)) ∧
        u (e i (.inr j)) < b i j + 1) := by sadef
    refine this.congr' fun u => ?_
    simp [S, ucube]
  have hπsa : ∀ i, Geo.SA kk (π₁ i) := fun i => by simp only [π₁]; sadef
  let F : (Fin (M₀ + 1) → ℝ) → ℂ := fun u => ∑ i, if S i u then f i (π₁ i u) else 0
  let G : (Fin (M₀ + 1) → ℝ) → ℂ := fun u => ∑ i, if S i u then g i (π₁ i u) else 0
  have hfs := fun i => (hf i).comp (hπsa i)
  have hgs := fun i => (hg i).comp (hπsa i)
  have hFv : ∀ i u, S i u → F u = f i (π₁ i u) := fun i u hi => by
    simp only [F]
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (hdis j i u h hi))
      (fun h => absurd (Finset.mem_univ i) h), ite_eq_left hi]
  have hGv : ∀ i u, S i u → G u = g i (π₁ i u) := fun i u hi => by
    simp only [G]
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (hdis j i u h hi))
      (fun h => absurd (Finset.mem_univ i) h), ite_eq_left hi]
  have hG0 : ∀ u, (∀ i, ¬ S i u) → G u = 0 := fun u h =>
    Finset.sum_eq_zero fun i _ => ite_eq_right (h i)
  refine ⟨M₀ + 1, F, G, by simp only [F]; sadef, by simp only [G]; sadef, ?_, ?_⟩
  · intro Φ hΦ
    have hfun : (fun u => Φ (F u) * G u) = fun u => ∑ i,
        (ucube (b i)).indicator (fun _ => (1 : ℂ)) (fun j => u (e i (.inr j)))
          * (fun x => Φ (f i x) * g i x) (fun j => u (e i (.inl j))) := by
      funext u
      by_cases h : ∃ i, S i u
      · obtain ⟨i, hi⟩ := h
        rw [Finset.sum_eq_single i _ (fun h => absurd (Finset.mem_univ i) h), hFv i u hi,
          hGv i u hi, Set.indicator_of_mem hi, one_mul]
        intro j _ hj
        rw [Set.indicator_of_notMem (fun h => hj (hdis j i u h hi)), zero_mul]
      · push Not at h
        rw [hG0 u h, mul_zero, Finset.sum_eq_zero]
        intro i _
        rw [Set.indicator_of_notMem (h i), zero_mul]
    have hc := fun i => cyl_integral (e i) (b i) (hΦ i)
    refine ⟨by rw [hfun]; exact integrable_finsetSum _ fun i _ => (hc i).1, ?_⟩
    rw [show ∫ u, Φ (F u) * G u = ∫ u, (fun u => Φ (F u) * G u) u from rfl, hfun,
      integral_finsetSum _ fun i _ => (hc i).1]
    exact Finset.sum_congr rfl fun i _ => (hc i).2
  · intro u hu
    by_cases h : ∃ i, S i u
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, π₁ i u, by rwa [← hGv i u hi], hFv i u hi⟩
    · push Not at h
      exact absurd (hG0 u h) hu

end SemialgMoments.K

end
