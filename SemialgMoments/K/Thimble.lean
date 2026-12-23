module

public import SemialgMoments.Thimble
public import SemialgMoments.K.Base
public import SemialgMoments.K.Assembly
public import SemialgMoments.K.SumFam

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `SemialgMoments.Thimble`. -/

open MeasureTheory MvPolynomial Filter Topology Set
open OAI.NumberTheory.Transcendence
open_orig Problem26 Problem26.Thimble

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

namespace SemialgMoments.K

theorem measurable_of_sa {N : ℕ} {f : (Fin N → ℝ) → ℂ} (hf : Geo.SA kk f) : Measurable f :=
  ThmZ.sa_measurable_complex hf

/-- Finite sums of functionals with thimble currents. -/
theorem HasThimble.sum {r : ℕ} {ν : Fin r → (ℂ → ℂ) → ℂ} {a ω c : ℂ} {γ₁ γ₂ : ℝ}
    (h : ∀ i, HasThimble (ν i) a ω c γ₁ γ₂) :
    HasThimble (fun X => ∑ i, ν i X) a ω c γ₁ γ₂ := by
  classical
  choose N F g hF hg hloc hb hR hR' using h
  choose R hR using hR
  obtain ⟨M, F', G, hF', hG, hint, hsupp⟩ := sumFam N F g hF hg
  refine ⟨M, F', G, hF', hG, ?_, ?_, ⟨∑ i, |R i|, ?_⟩, ?_⟩
  · intro K hK hKV
    have key : ∀ {n : ℕ} (T k : (Fin n → ℝ) → ℂ), (fun x => K.indicator (fun _ => (1 : ℂ)) (T x) * k x)
        = (T ⁻¹' K).indicator k := by
      intro n T k
      funext x
      by_cases hx : T x ∈ K
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ T ⁻¹' K from hx), one_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ T ⁻¹' K from hx), zero_mul]
    have hm : ∀ {n : ℕ} {T : (Fin n → ℝ) → ℂ}, Geo.SA kk T → MeasurableSet (T ⁻¹' K) :=
      fun hT => measurable_of_sa hT hK.isClosed.measurableSet
    have := (hint (K.indicator fun _ => 1) fun i => by
      rw [key, integrable_indicator_iff (hm (hF i))]; exact hloc i K hK hKV).1
    rwa [key, integrable_indicator_iff (hm hF')] at this
  · intro X hX
    have hi : ∀ i, Integrable (fun x => dbar X (F i x) * g i x) := fun i =>
      integrable_pf (measurable_of_sa (hF i))
        (measurable_of_sa (hg i)).aestronglyMeasurable (continuous_dbar hX.1)
        hX.2.1.isCompact (fun z hz => dbar_eq_zero_of_notMem hz)
        (hloc i _ hX.2.1.isCompact hX.2.2)
    rw [(hint (dbar X) hi).2]
    exact Finset.sum_congr rfl fun i _ => hb i X hX
  · intro u hu
    obtain ⟨i, x, hx, he⟩ := hsupp u hu
    rw [he]
    exact ((hR i x hx).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · intro u hu
    obtain ⟨i, x, hx, he⟩ := hsupp u hu
    rw [he]; exact hR' i x hx

/-- **Thimble theorem for a semialgebraic pair** (paper, Theorem 4.2). The radius `R'` only enters
the condition on the bending parameter `c`; it is void for `c = 0`. -/
theorem thimble_of_pieces (hT : EtThimble) (h1 : EtKDFinite) (hD : PieceDecomp) {N : ℕ}
    (f g : (Fin N → ℝ) → ℂ) (hf : Geo.SA kk f) (hg : Geo.SA kk g)
    (hint : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x)) :
    ∃ (E : Set ℂ) (R' : ℝ), E.Finite ∧ E ⊆ (Qb : Set ℂ) ∧ 0 ≤ R' ∧
      ∀ a ω c : ℂ, a ∈ Qb → ω ∈ Qb → ω ≠ 0 → c ∈ Qb →
        ‖c‖ * (‖ω‖ * (R' + ‖a‖) + 1) ≤ 1 / 2 → ∀ γ₁ γ₂ : ℝ, GoodAngles γ₁ γ₂ →
        (∀ s ∈ cReg a ω c γ₁ γ₂, s ∉ E) →
        HasThimble (fun X => ∫ x, X (f x) * g x) a ω c γ₁ γ₂ := by
  obtain ⟨r, p, hp⟩ := hD N f g hf hg hint
  have hbd : ∀ i, ∃ C : ℝ, ∀ x ∈ cube (p i).n, ‖ev (p i).U ((p i).q x)‖ ≤ C := fun i =>
    (isCompact_Icc : IsCompact (cube (p i).n)).exists_bound_of_continuousOn
      ((MvPolynomial.continuous_eval (p i).U).comp_continuousOn (p i).cont_q)
  choose C hC using hbd
  refine ⟨⋃ i, (p i).S.KD (p i).U, ∑ i, |C i|,
    Set.finite_iUnion fun i => (h1 _ _ (p i).S _ (p i).hU).1,
    Set.iUnion_subset fun i => (h1 _ _ (p i).S _ (p i).hU).2,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro a ω c ha hω hω0 hc hcR γ₁ γ₂ hγ hE
  have hi : ∀ i, HasThimble (p i).int a ω c γ₁ γ₂ := fun i => by
    refine hT (p i) a ω c ha hω hω0 hc (fun x hx => le_trans ?_ hcR) γ₁ γ₂ hγ
      fun s hs hsK => hE s hs (Set.mem_iUnion.2 ⟨i, hsK⟩)
    have h1 : ‖ev (p i).U ((p i).q x)‖ ≤ ∑ i, |C i| := ((hC i x hx).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ 1) (norm_nonneg c)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left h1 _))
      (norm_nonneg ω)
  obtain ⟨M, F, G, hF, hG, hloc, hb, hR, hR'⟩ := HasThimble.sum hi
  refine ⟨M, F, G, hF, hG, hloc, fun X hX => ?_, hR, hR'⟩
  have hXc : Continuous X := hX.1.continuous
  obtain ⟨K, hK⟩ := hXc.bounded_above_of_compact_support hX.2.1
  exact (hb X hX).trans (hp X hXc.measurable fun R => ⟨K, fun s _ => hK s⟩).2.symm

end SemialgMoments.K

end
