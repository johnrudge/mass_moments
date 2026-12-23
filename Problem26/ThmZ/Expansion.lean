module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Period expansions at `w → 0+`

`PeriodExpansion F`: `F(w) = p(1/w) + o(1)` as `w → 0+`, for a polynomial `p` all of whose
coefficients lie in the KZ period ring. If moreover `F(w) → L` then `L ∈ periodRing`
(`PeriodExpansion.mem_of_tendsto`).
-/

@[expose] public section
noncomputable section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence Filter Topology Polynomial

/-- All coefficients in the KZ period ring. -/
def PeriodPoly (p : ℂ[X]) : Prop := ∀ k, p.coeff k ∈ KZ.periodRing

/-- `F w = p (1/w) + o(1)` as `w → 0+`, with `p` having period coefficients. -/
def PeriodExpansion (F : ℝ → ℂ) : Prop :=
  ∃ p : ℂ[X], PeriodPoly p ∧
    Tendsto (fun w : ℝ => F w - p.eval ((w : ℂ)⁻¹)) (𝓝[>] 0) (𝓝 0)

namespace PeriodPoly

lemma add {p q : ℂ[X]} (hp : PeriodPoly p) (hq : PeriodPoly q) : PeriodPoly (p + q) :=
  fun k => by rw [coeff_add]; exact add_mem (hp k) (hq k)

lemma C {c : ℂ} (hc : c ∈ KZ.periodRing) : PeriodPoly (Polynomial.C c) := by
  intro k
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact zero_mem _

lemma X : PeriodPoly (Polynomial.X : ℂ[X]) := by
  intro k
  rw [coeff_X]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

lemma mul {p q : ℂ[X]} (hp : PeriodPoly p) (hq : PeriodPoly q) : PeriodPoly (p * q) := by
  intro k
  rw [coeff_mul]
  exact sum_mem fun x _ => mul_mem (hp _) (hq _)

lemma pow {p : ℂ[X]} (hp : PeriodPoly p) (n : ℕ) : PeriodPoly (p ^ n) := by
  induction n with
  | zero => simpa using C (one_mem KZ.periodRing)
  | succ n ih => rw [pow_succ]; exact ih.mul hp

end PeriodPoly

namespace PeriodExpansion

variable {F G : ℝ → ℂ}

lemma add (hF : PeriodExpansion F) (hG : PeriodExpansion G) :
    PeriodExpansion (fun w => F w + G w) := by
  obtain ⟨p, hp, h⟩ := hF
  obtain ⟨q, hq, h'⟩ := hG
  refine ⟨p + q, hp.add hq, ?_⟩
  simpa [eval_add, add_sub_add_comm] using h.add h'

lemma const_mul {c : ℂ} (hc : c ∈ KZ.periodRing) (hF : PeriodExpansion F) :
    PeriodExpansion (fun w => c * F w) := by
  obtain ⟨p, hp, h⟩ := hF
  refine ⟨Polynomial.C c * p, (PeriodPoly.C hc).mul hp, ?_⟩
  simpa [eval_mul, ← mul_sub] using h.const_mul c

lemma congr (hF : PeriodExpansion F) (h : F =ᶠ[𝓝[>] 0] G) : PeriodExpansion G := by
  obtain ⟨p, hp, h'⟩ := hF
  exact ⟨p, hp, h'.congr' (h.mono fun w hw => by simp [hw])⟩

lemma of_tendsto {c : ℂ} (hc : c ∈ KZ.periodRing) (h : Tendsto F (𝓝[>] 0) (𝓝 c)) :
    PeriodExpansion F :=
  ⟨Polynomial.C c, PeriodPoly.C hc, by simpa using h.sub_const c⟩

lemma zero : PeriodExpansion (fun _ => 0) := of_tendsto (zero_mem _) tendsto_const_nhds

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} (h : ∀ i ∈ s, PeriodExpansion (F i)) :
    PeriodExpansion (fun w => ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

/-- `w ↦ c · w^{-k}` for a period `c`. -/
lemma monomial {c : ℂ} (hc : c ∈ KZ.periodRing) (k : ℕ) :
    PeriodExpansion (fun w => c * ((w : ℂ)⁻¹) ^ k) :=
  ⟨Polynomial.C c * Polynomial.X ^ k, (PeriodPoly.C hc).mul (PeriodPoly.X.pow k),
    by simp⟩

/-- A polynomial in `1/w` converging as `w → 0+` has its limit equal to its constant term. -/
lemma poly_limit {p : ℂ[X]} {L : ℂ}
    (h : Tendsto (fun w : ℝ => p.eval ((w : ℂ)⁻¹)) (𝓝[>] 0) (𝓝 L)) : L = p.coeff 0 := by
  have hz : Tendsto (fun w : ℝ => ‖((w : ℂ)⁻¹)‖) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [abs_of_pos (show (0:ℝ) < w from hw)]
  by_cases hd : 0 < degree p
  · have h1 := p.tendsto_norm_atTop hd hz
    exact absurd (h.norm) (not_tendsto_nhds_of_tendsto_atTop h1 _)
  · rw [eq_C_of_degree_le_zero (not_lt.mp hd)] at h
    simp only [eval_C] at h
    have := tendsto_nhds_unique h tendsto_const_nhds
    rw [this]

theorem mem_of_tendsto (hF : PeriodExpansion F) {L : ℂ} (h : Tendsto F (𝓝[>] 0) (𝓝 L)) :
    L ∈ KZ.periodRing := by
  obtain ⟨p, hp, h'⟩ := hF
  have : Tendsto (fun w : ℝ => p.eval ((w : ℂ)⁻¹)) (𝓝[>] 0) (𝓝 L) := by
    simpa using h.sub h'
  rw [poly_limit this]
  exact hp 0

end PeriodExpansion

end Problem26.ThmZ
