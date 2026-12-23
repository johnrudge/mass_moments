module

public import Problem26.ThmZ.Meas
public import OAI.NumberTheory.Transcendence.Geo.SA.Points
public import OAI.NumberTheory.Transcendence.Geo.SA.Tactic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A finite family of semialgebraic pairs is one semialgebraic pair

`sumFam`: the terms `(N i, f i, g i)`, `i : Fin r`, are placed in disjoint cylinders of `ℝ^M`,
`M = max N i + 1`: the last coordinate lies in `(i, i+1)`, the other surplus coordinates in `(0,1)`.
-/

open MeasureTheory Set
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The unit cube with lower corner `b`. -/
def ucube {k : ℕ} (b : Fin k → ℝ) : Set (Fin k → ℝ) := Set.pi univ fun j => Ioo (b j) (b j + 1)

theorem measurableSet_ucube {k : ℕ} (b : Fin k → ℝ) : MeasurableSet (ucube b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem volume_ucube {k : ℕ} (b : Fin k → ℝ) : volume (ucube b) = 1 := by
  rw [ucube, Real.volume_pi_Ioo]; simp

/-- Adding surplus coordinates in a unit cube does not change integrals. -/
theorem cyl_integral {n k M : ℕ} (e : Fin n ⊕ Fin k ≃ Fin M) (b : Fin k → ℝ)
    {h : (Fin n → ℝ) → ℂ} (hh : Integrable h) :
    Integrable (fun u : Fin M → ℝ => (ucube b).indicator (fun _ => (1 : ℂ)) (fun j => u (e (.inr j)))
      * h fun j => u (e (.inl j))) ∧
    ∫ u : Fin M → ℝ, (ucube b).indicator (fun _ => (1 : ℂ)) (fun j => u (e (.inr j)))
      * h (fun j => u (e (.inl j))) = ∫ x, h x := by
  let E := (MeasurableEquiv.piCongrLeft (fun _ : Fin M => ℝ) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin k => ℝ)
  have hE : MeasurePreserving E volume volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin M => ℝ) e).symm).trans
      (volume_measurePreserving_sumPiEquivProdPi fun _ : Fin n ⊕ Fin k => ℝ)
  have hEu : ∀ u, E u = (fun j => u (e (.inl j)), fun j => u (e (.inr j))) := fun u => rfl
  let χ : (Fin k → ℝ) → ℂ := (ucube b).indicator fun _ => 1
  have hχ : Integrable χ := by
    refine (integrable_indicator_iff (measurableSet_ucube b)).2 ?_
    exact integrableOn_const (by rw [volume_ucube]; simp)
  have hχ1 : ∫ y, χ y = 1 := by
    rw [integral_indicator (measurableSet_ucube b)]
    simp [Measure.real, volume_ucube]
  have hp : Integrable (fun z : (Fin n → ℝ) × (Fin k → ℝ) => h z.1 * χ z.2) volume :=
    Integrable.mul_prod hh hχ
  have hfun : (fun u : Fin M → ℝ => (ucube b).indicator (fun _ => (1 : ℂ))
      (fun j => u (e (.inr j))) * h fun j => u (e (.inl j)))
      = (fun z : (Fin n → ℝ) × (Fin k → ℝ) => h z.1 * χ z.2) ∘ E := by
    funext u
    simp only [Function.comp_apply, hEu, χ]
    ring
  rw [hfun]
  refine ⟨(hE.integrable_comp_emb E.measurableEmbedding).2 hp, ?_⟩
  rw [show ∫ u, ((fun z : (Fin n → ℝ) × (Fin k → ℝ) => h z.1 * χ z.2) ∘ E) u
      = ∫ z : (Fin n → ℝ) × (Fin k → ℝ), h z.1 * χ z.2 from
      hE.integral_comp E.measurableEmbedding
        (fun z : (Fin n → ℝ) × (Fin k → ℝ) => h z.1 * χ z.2), Measure.volume_eq_prod, integral_prod_mul, hχ1,
    mul_one]

/-- **The combination lemma.** -/
theorem sumFam {r : ℕ} (N : Fin r → ℕ) (f g : ∀ i, (Fin (N i) → ℝ) → ℂ)
    (hf : ∀ i, Geo.SA ∅ (f i)) (hg : ∀ i, Geo.SA ∅ (g i)) :
    ∃ (M : ℕ) (F G : (Fin M → ℝ) → ℂ), Geo.SA ∅ F ∧ Geo.SA ∅ G ∧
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
  have hSsa : ∀ i, Geo.SA ∅ (S i) := by
    intro i
    have hb : ∀ j, Geo.SA ∅ (fun _ : Fin (M₀ + 1) → ℝ => b i j) := fun j =>
      Geo.SA.const (Geo.SA.real_alg (by
        simp only [b]; split
        · exact isAlgebraic_natCast _
        · exact isAlgebraic_zero))
    have : Geo.SA ∅ (fun u : Fin (M₀ + 1) → ℝ => ∀ j, b i j < u (e i (.inr j)) ∧
        u (e i (.inr j)) < b i j + 1) := by sadef
    refine this.congr' fun u => ?_
    simp [S, ucube]
  have hπsa : ∀ i, Geo.SA ∅ (π₁ i) := fun i => by simp only [π₁]; sadef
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

end SemialgMoments

end
