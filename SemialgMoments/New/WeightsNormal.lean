module

public import SemialgMoments.New.WeightsAlg
public import SemialgMoments.New.WeightsSpec
public import SemialgMoments.New.WeightsDefs
public import SemialgMoments.R.Pair

/-!
# Weights with algebraic normalised moments (paper, `thm:weights`)
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {n : ℕ} {h : (Fin n → ℝ) → ℂ}

/-- `M ℚ̄ ∩ π𝒫 = 0` if `M ∉ π𝒫` (paper, (eq:MQ)). -/
theorem weights_MQ {M : ℂ} (hM : ¬ piP M) {a : ℂ} (ha : a ∈ KZ.Qbar) (hp : piP (M * a)) : a = 0 := by
  by_contra h0
  obtain ⟨p, hp, he⟩ := hp
  refine hM ⟨p * a⁻¹, mul_mem hp (qbar_mem_periodRing (inv_mem ha)), ?_⟩
  rw [← mul_assoc, ← he, mul_inv_cancel_right₀ h0]

/-- The semialgebraic pair `(g h dx, f)`, for `f, g` with algebraic coefficients. -/
def weightPair (hh : SemialgFun h) (hi : WeightIntegrable h) (f g : MvPolynomial (Fin n) ℂ)
    (hf : ∀ s, f.coeff s ∈ KZ.Qbar) (hg : ∀ s, g.coeff s ∈ KZ.Qbar) : SemialgPair where
  r := 1
  N _ := n
  f _ := evR f
  g _ := fun x => evR g x * h x
  semialg_f _ := semialgFun_iff.2 (sa_evR hf)
  semialg_g _ := semialgFun_iff.2 (by
    have h1 := sa_evR hg
    have h2 := semialgFun_iff.1 hh
    sadef)
  integrable _ m := by
    refine (hi.poly (f ^ m * g)).congr (ae_of_all _ fun x => ?_)
    simp only [evR, map_mul, map_pow, mul_assoc]

theorem weightPair_moment (hh : SemialgFun h) (hi : WeightIntegrable h)
    (f g : MvPolynomial (Fin n) ℂ) (hf : ∀ s, f.coeff s ∈ KZ.Qbar) (hg : ∀ s, g.coeff s ∈ KZ.Qbar)
    (m : ℕ) : (weightPair hh hi f g hf hg).moment m = weightMoment h f g m := by
  change ∑ _i : Fin 1, ∫ x, evR f x ^ m * (evR g x * h x) = _
  simp only [Finset.univ_unique, Finset.sum_singleton, weightMoment, mul_assoc]

/-- The same pair over `ℝ`, for arbitrary complex coefficients. -/
def weightPairR (hh : SemialgFun h) (hi : WeightIntegrable h) (f g : MvPolynomial (Fin n) ℂ) :
    SemialgPairR where
  r := 1
  N _ := n
  f _ := evR f
  g _ := fun x => evR g x * h x
  semialg_f _ := semialgFunR_iff.2 (sa_evR_real f)
  semialg_g _ := semialgFunR_iff.2 (by
    have h1 := sa_evR_real g
    have h2 : Geo.SA Set.univ h := (semialgFun_iff.1 hh).mono (Set.empty_subset _)
    sadef)
  integrable _ m := by
    refine (hi.poly (f ^ m * g)).congr (ae_of_all _ fun x => ?_)
    simp only [evR, map_mul, map_pow, mul_assoc]

theorem weightPairR_moment (hh : SemialgFun h) (hi : WeightIntegrable h)
    (f g : MvPolynomial (Fin n) ℂ) : (weightPairR hh hi f g).moment = weightMoment h f g := by
  funext m
  change ∑ _i : Fin 1, ∫ x, evR f x ^ m * (evR g x * h x) = _
  simp only [Finset.univ_unique, Finset.sum_singleton, weightMoment, mul_assoc]

/-- `M_m = M · L(f^m g)`, where `L(x^β) = M⁻¹ ∫ x^β h`. -/
theorem weightMoment_eq_func (hi : WeightIntegrable h) (M : ℂ)
    (f g : MvPolynomial (Fin n) ℂ) (m : ℕ) :
    M⁻¹ * weightMoment h f g m =
      func (fun β => (∫ x, (∏ i, (x i : ℂ) ^ β i) * h x) / M) (f ^ m * g) := by
  have h1 := integral_func volume h hi (f ^ m * g)
  simp only [evR, map_mul, map_pow] at h1
  simp only [weightMoment, evR]
  rw [h1, func, func, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The level sets of a non-constant polynomial are null sets. -/
theorem weights_level_null {f : MvPolynomial (Fin n) ℂ} (hf : ∀ c, f ≠ MvPolynomial.C c) (a : ℂ) :
    volume (evR f ⁻¹' {a}) = 0 := by
  have h4 := ae_evR_ne_zero (f := f - MvPolynomial.C a) (sub_ne_zero.2 (hf a))
  rw [ae_iff] at h4
  refine measure_mono_null (fun x hx => ?_) h4
  have hx : evR f x = a := hx
  simp only [mem_ofPred_eq, not_not]
  simp only [evR, map_sub, MvPolynomial.eval_C] at hx ⊢
  rw [hx, sub_self]

section

variable (hh : SemialgFun h) (hi : WeightIntegrable h) (hM : ¬ piP (∫ x, h x))
  (hu : ∀ β : Fin n →₀ ℕ, (∫ x, (∏ i, (x i : ℂ) ^ β i) * h x) / (∫ x, h x) ∈ KZ.Qbar)

include hh hi hM hu

/-- (i) -/
theorem weights_i (f g : MvPolynomial (Fin n) ℂ) (hf : f ≠ 0)
    (h0 : ∃ m₀, ∀ m ≥ m₀, weightMoment h f g m = 0) : ∀ m, weightMoment h f g m = 0 := by
  classical
  intro j
  by_contra hj
  obtain ⟨m₀, h0⟩ := h0
  set M := ∫ x, h x with hMdef
  have hM0 : M ≠ 0 := fun h0 => hM (by rw [h0]; exact piP_zero)
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hf
  obtain ⟨σ, _, P, c, x, h1, h2, h3⟩ := weights_generic (fun β => ⟨_, hu β⟩) f g s
  simp only [← weightMoment_eq_func hi M] at h1 h3
  obtain ⟨y, hy, h4, h5⟩ := weights_exists_point (fun m => P (m₀ + m))
    (fun k : Bool => cond k (P j) c) ⟨x, fun m => by
      rw [h1, h0 _ (Nat.le_add_right _ _), mul_zero], fun k => by
      cases k
      · exact h2.trans_ne hs
      · exact (h1 j).trans_ne (mul_ne_zero (inv_ne_zero hM0) hj)⟩
  obtain ⟨f', g', hf', hg', h6, h7⟩ := h3 y hy
  have hc : AddMonoidAlgebra.coeff f' s ≠ 0 := h6 ▸ h5 false
  have hf0 : f' ≠ 0 := fun h => hc (by rw [h]; rfl)
  have hj' : M⁻¹ * weightMoment h f' g' j ≠ 0 := h7 j ▸ h5 true
  have halg : M⁻¹ * weightMoment h f' g' j ∈ KZ.Qbar := by
    rw [← h7]
    have := MvPolynomial.aeval_algebraMap_apply (A := KZ.Qbar) ℂ (fun t => ⟨y t, hy t⟩) (P j)
    exact this ▸ (MvPolynomial.aeval (fun t => (⟨y t, hy t⟩ : KZ.Qbar)) (P j)).2
  obtain ⟨h8, -, h9⟩ := theorem_mass (weightPair hh hi f' g' hf' hg') ⟨m₀, fun m hm => by
    rw [weightPair_moment]
    have := h4 (m - m₀)
    rw [Nat.add_sub_cancel' hm, h7] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hM0)⟩
  refine hj' (weights_MQ hM halg ?_)
  rw [mul_inv_cancel_left₀ hM0]
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · have e : (weightPair hh hi f' g' hf' hg').mass {0}ᶜ = weightMoment h f' g' 0 := by
      change ∑ _i : Fin 1, ∫ x in evR f' ⁻¹' {0}ᶜ, evR g' x * h x = _
      simp only [Finset.univ_unique, Finset.sum_singleton, weightMoment, pow_zero, one_mul]
      have : evR f' ⁻¹' {0}ᶜ =ᵐ[volume] univ := eventuallyEqSet_univ.2 (ae_evR_ne_zero hf0)
      rw [setIntegral_congr_set this, setIntegral_univ]
    rwa [e] at h8
  · rw [← weightPair_moment hh hi f' g' hf' hg']; exact h9 j hpos

/-- (ii) -/
theorem weights_ii (f g : MvPolynomial (Fin n) ℂ) (hf : ∀ c, f ≠ MvPolynomial.C c)
    (hne : ∃ m, weightMoment h f g m ≠ 0) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk (weightMoment h f g)) := by
  classical
  intro halg
  obtain ⟨j, hj⟩ := hne
  set M := ∫ x, h x with hMdef
  have hM0 : M ≠ 0 := fun h0 => hM (by rw [h0]; exact piP_zero)
  obtain ⟨s, hs0, hs⟩ := exists_coeff_of_nonconst hf
  obtain ⟨σ, _, P, c, x, h1, h2, h3⟩ := weights_generic (fun β => ⟨_, hu β⟩) f g s
  simp only [← weightMoment_eq_func hi M] at h1 h3
  have halg' : IsAlgebraic (Polynomial ℂ)
      (PowerSeries.mk fun m => MvPolynomial.aeval x (P m)) := by
    have e : (PowerSeries.mk fun m => MvPolynomial.aeval x (P m)) =
        algebraMap (Polynomial ℂ) (PowerSeries ℂ) (Polynomial.C M⁻¹) *
          PowerSeries.mk (weightMoment h f g) := by
      ext m
      rw [PowerSeries.algebraMap_apply']
      simp [h1]
    rw [e]
    exact (isAlgebraic_algebraMap _).mul halg
  obtain ⟨y, hy, -, h5, h6⟩ := weights_exists_point_algebraic P (fun e : Empty => e.elim)
    (fun k : Bool => cond k (P j) c) (x := x) (fun e => e.elim) (fun k => by
      cases k
      · exact h2.trans_ne hs
      · exact (h1 j).trans_ne (mul_ne_zero (inv_ne_zero hM0) hj)) halg'
  obtain ⟨f', g', hf', hg', h7, h8⟩ := h3 y hy
  have hc : AddMonoidAlgebra.coeff f' s ≠ 0 := h7 ▸ h5 false
  have hf1 : ∀ c, f' ≠ MvPolynomial.C c := fun c h => hc (by
    rw [h]; exact MvPolynomial.coeff_C_of_ne_zero hs0 c)
  have hval : ∀ m, M⁻¹ * (weightPair hh hi f' g' hf' hg').moment m =
      MvPolynomial.aeval y (P m) := fun m => by rw [weightPair_moment, h8]
  have h9 := weights_moments_eq_zero (weightPair hh hi f' g' hf' hg') hM0
    (fun a ha hp => weights_MQ hM ha hp) (fun m => by
      rw [hval]
      have := MvPolynomial.aeval_algebraMap_apply (A := KZ.Qbar) ℂ (fun t => ⟨y t, hy t⟩) (P m)
      exact this ▸ (MvPolynomial.aeval (fun t => (⟨y t, hy t⟩ : KZ.Qbar)) (P m)).2)
    (fun a => Finset.sum_eq_zero fun i _ => setIntegral_measure_zero _ (weights_level_null hf1 a))
    (by simpa only [hval] using h6) j
  refine h5 true ?_
  change MvPolynomial.aeval y (P j) = 0
  rw [← hval, h9, mul_zero]

/-- (iii), first statement. -/
theorem weights_iii (f g : MvPolynomial (Fin n) ℂ) (hf : f ≠ 0)
    (hne : ∃ m, weightMoment h f g m ≠ 0) : 0 < limsupRoot (weightMoment h f g) := by
  obtain ⟨m, hm⟩ := hne
  rw [← weightPairR_moment hh hi]
  obtain ⟨C, R, hR, hb⟩ := (weightPairR hh hi f g).moment_bound
  refine lt_of_le_of_ne (limsupRoot_nonneg hb hR) fun h0 => hm ?_
  have h1 := (theorem_growth_real _).1 h0.symm
  rw [weightPairR_moment] at h1
  exact weights_i hh hi hM hu f g hf h1 m

/-- If `∫ f^m h = 0` for all large `m`, then `f = 0`. -/
theorem weights_eq_zero (f : MvPolynomial (Fin n) ℂ)
    (h0 : ∃ m₀, ∀ m ≥ m₀, ∫ x, evR f x ^ m * h x = 0) : f = 0 := by
  by_contra hf
  have e : ∀ m, weightMoment h f 1 m = ∫ x, evR f x ^ m * h x := fun m => by
    simp only [weightMoment, evR, map_one, mul_one]
  have h1 := weights_i hh hi hM hu f 1 hf (by simpa only [e] using h0) 0
  rw [e] at h1
  simp only [pow_zero, one_mul] at h1
  exact hM (by rw [h1]; exact piP_zero)

/-- **`thm:weights`.** -/
theorem theorem_weights : WeightConclusions h hi where
  vanishing := weights_i hh hi hM hu
  transcendental := weights_ii hh hi hM hu
  growth := weights_iii hh hi hM hu
  eq_zero := weights_eq_zero hh hi hM hu
  mathieu := fun f hf g => ⟨1, fun m hm => by
    have : f = 0 := weights_eq_zero hh hi hM hu f ⟨1, fun m hm => by
      have : ∫ x, evR (f ^ m) x * h x = 0 := hf m hm
      simpa only [evR, map_pow] using this⟩
    rw [this, zero_pow (by omega), mul_zero]
    exact Submodule.zero_mem _⟩

end

end SemialgMoments

end
