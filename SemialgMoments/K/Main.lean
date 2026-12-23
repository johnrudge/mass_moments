module

public import SemialgMoments.K.AlgThm
public import SemialgMoments.K.LimsupAlg
public import SemialgMoments.K.RealClosed

/-!
# The main theorems over an arbitrary real closed field `k ⊆ ℝ`

Definitions needed to read the statements:
* `K/Defs` (Mathlib only): `SemialgPair k`, `moment`, `mass`, `GermIs`, `adjoinI k = k(i)`,
  `periodRing k = 𝒫_k`, `piP k c : c ∈ π𝒫_k`;
* `PairThms`: `limsupRoot M = limsup |M_m|^{1/m}`; `Rational`: `IsPrincipalPart r a c`:
  `r = Σ_{j<n} c_j (s-a)^{-j-1} + (analytic at a)` near `a`, and `c_j = 0` for `j ≥ n`.

`[IsRealClosed k]` is Mathlib's class. By `isRealClosed_iff` it says that every real number which is
algebraic over `k` lies in `k`.

The numbers are those of the paper the paper. `K/Special.lean` compares the
case `k = ℝ_alg` with `SemialgMoments.Main`, and treats `k = ℝ`.
-/

open MeasureTheory Set Filter Topology

@[expose] public section
noncomputable section

namespace SemialgMoments.K

/-- The coefficient field `k`, for the internal files. -/
@[instance_reducible] def coeffOf (k : IntermediateField ℚ ℝ) [IsRealClosed k] : Coeff :=
  ⟨k, fun _ h => mem_of_isAlgebraic h⟩

/-- Theorem 1.6 in the form with a finitely supported family. -/
theorem theorem_alg_family [Coeff] (hpi : (Real.pi : ℂ)⁻¹ ∉ periodRing KR) (P : SemialgPair KR)
    (hm : ∀ m, P.moment m ∈ Qb) (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)) :
    ∃ c : Qb →₀ Qb, (∀ m, P.moment m = c.sum fun a b => (b : ℂ) * (a : ℂ) ^ m) ∧
      ∀ a : Qb, piP KR (c a - P.mass {(a : ℂ)}) := by
  classical
  obtain ⟨S, c, h1, ⟨T, hT⟩, h3⟩ := theorem_alg_i hpi P hm halg
  let S' : Finset Qb := S.preimage Subtype.val Subtype.val_injective.injOn
  let c' : Qb → Qb := fun a => if h : (a : ℂ) ∈ S then ⟨c a, (h1 a h).2.1⟩ else 0
  have hc' : ∀ a : Qb, (a : ℂ) ∈ S → (c' a : ℂ) = c a := fun a h => by simp only [c', dite_true, h]
  have hmem : ∀ a : Qb, a ∈ S' ↔ (a : ℂ) ∈ S := fun a => Finset.mem_preimage
  refine ⟨Finsupp.onFinset S' c' fun a ha => ?_, fun m => ?_, fun a => ?_⟩
  · by_contra h
    exact ha (by simp only [c']; rw [dif_neg (fun h' => h ((hmem a).2 h'))])
  · rw [h3, Finsupp.onFinset_sum _ (fun a => by simp), eq_comm]
    refine Finset.sum_bij (fun a _ => (a : ℂ)) (fun a ha => (hmem a).1 ha)
      (fun a _ b _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (h1 a ha).1⟩, (hmem _).2 ha, rfl⟩)
      fun a ha => ?_
    rw [hc' a ((hmem a).1 ha)]
  · rw [Finsupp.onFinset_apply]
    by_cases h : (a : ℂ) ∈ S
    · rw [hc' a h]; exact (h1 a h).2.2
    have h0 : (c' a : ℂ) = 0 := by simp only [c']; rw [dif_neg h]; rfl
    rw [h0]
    obtain ⟨M, f, g, R, hn, hmm, hB⟩ := P.exists_nice
    rw [← hB _ (measurableSet_singleton _)]
    have hd : ∀ s ∉ (S : Set ℂ), DifferentiableAt ℂ (fun s => ∑ b ∈ S, c b / (s - b)) s := by
      intro s hs
      refine DifferentiableAt.fun_sum fun b hb => (differentiableAt_const _).div (by fun_prop) ?_
      exact sub_ne_zero.2 fun h => hs (h ▸ hb)
    refine (principal_parts_at hn S.finite_toSet hd (R₂ := max R T) (fun s hs => ?_) a.2 (n := 0)
      (c := fun _ => 0) (h := fun s => ∑ b ∈ S, c b / (s - b)) (hd _ h).continuousAt ?_ ?_).1
    · have e1 := hasSum_Phi hn.meas_f hn.bd hn.int_g ((le_max_left _ _).trans_lt hs)
      have e2 := hT s ((le_max_right _ _).trans_lt hs)
      simp_rw [← hmm] at e2
      exact e1.unique e2
    all_goals simp

/-! ## The theorems -/

variable {k : IntermediateField ℚ ℝ} [IsRealClosed k]

/-- **Theorem 1.2** (mass theorem) over `k`. -/
theorem thm_1_2 (P : SemialgPair k) (h : ∃ m₀, ∀ m ≥ m₀, P.moment m = 0) :
    piP k (P.mass {0}ᶜ) ∧ (∀ a ≠ 0, piP k (P.mass {a})) ∧ ∀ j ≥ 1, piP k (P.moment j) :=
  letI := coeffOf k; theorem_mass P h

/-- The version of **Corollary 1.3** for `k` with `1/π ∉ 𝒫_k`. -/
theorem cor_1_3 (hpi : (Real.pi : ℂ)⁻¹ ∉ periodRing k) (P : SemialgPair k)
    (h0 : P.mass {0}ᶜ ≠ 0) (hk : P.mass {0}ᶜ ∈ adjoinI k) : ∀ m₀, ∃ m ≥ m₀, P.moment m ≠ 0 :=
  letI := coeffOf k; corollary_alg hpi P h0 hk

/-- **Theorem 1.4** (principal parts) over `k`. `c j` is the coefficient of `(s-a)^{-j-1}`. -/
theorem thm_1_4 (P : SemialgPair k) (r : RatFunc ℂ) (h : P.GermIs r) :
    (∀ a, r.denom.eval a = 0 → a ∈ adjoinI k) ∧
    ∀ a c, IsPrincipalPart (fun s => r.eval (RingHom.id ℂ) s) a c →
      piP k (c 0 - P.mass {a}) ∧ ∀ j ≥ 1, piP k (c j) :=
  letI := coeffOf k; theorem_rational P r h

/-- **Proposition 1.5** (sharpness) over `k`, first part. -/
theorem prop_1_5 {c : ℂ} (hc : piP k c) :
    ∃ P : SemialgPair k, (∀ m ≥ 1, P.moment m = 0) ∧ P.mass {0} = 0 ∧ P.moment 0 = c :=
  letI := coeffOf k; proposition_sharp hc

/-- **Proposition 1.5** (sharpness) over `k`, second part. -/
theorem prop_1_5' : (Real.pi : ℂ)⁻¹ ∉ periodRing k ↔
    ¬ ∃ P : SemialgPair k, (∀ m ≥ 1, P.moment m = 0) ∧ P.mass {0}ᶜ = 1 :=
  letI := coeffOf k; not_congr proposition_sharp_iff

/-- **Theorem 1.6** (algebraic generating functions) over `k` with `1/π ∉ 𝒫_k`. (`0 ^ 0 = 1`.) -/
theorem thm_1_6 (hpi : (Real.pi : ℂ)⁻¹ ∉ periodRing k) (P : SemialgPair k)
    (hm : ∀ m, P.moment m ∈ adjoinI k)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)) :
    ∃ c : adjoinI k →₀ adjoinI k,
      (∀ m, P.moment m = c.sum fun a b => (b : ℂ) * (a : ℂ) ^ m) ∧
      ∀ a : adjoinI k, piP k (c a - P.mass {(a : ℂ)}) :=
  letI := coeffOf k; theorem_alg_family hpi P hm halg

/-- **Theorem 1.8** (growth dichotomy) over `k`, first part. -/
theorem thm_1_8 (P : SemialgPair k) :
    limsupRoot P.moment = 0 ↔ ∃ m₀, ∀ m ≥ m₀, P.moment m = 0 :=
  letI := coeffOf k; theorem_growth P

/-- **Theorem 1.8** (growth dichotomy) over `k`, second part. -/
theorem thm_1_8' (P : SemialgPair k) : limsupRoot P.moment ∈ k :=
  letI := coeffOf k; theorem_growth_algebraic P

/-! ## Remarks on the hypothesis `1/π ∉ 𝒫_k` -/

omit [IsRealClosed k] in
/-- The equivalence of the two conditions (1.2): `1/π ∉ 𝒫_k` iff `k(i) ∩ π𝒫_k = {0}`. -/
theorem inv_pi_not_mem_iff :
    (Real.pi : ℂ)⁻¹ ∉ periodRing k ↔ ∀ a ∈ adjoinI k, piP k a → a = 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · rintro h a ha ⟨p, hp, rfl⟩
    by_contra h0
    refine h ?_
    have : (Real.pi : ℂ)⁻¹ = (Real.pi * p)⁻¹ * p := by
      have hp0 : p ≠ 0 := right_ne_zero_of_mul h0
      field_simp
    rw [this]
    exact mul_mem (mem_periodRing_of_mem (inv_mem ha)) hp
  · intro h h'
    exact one_ne_zero (h 1 (one_mem _) ⟨_, h', (mul_inv_cancel₀ hπ).symm⟩)

omit [IsRealClosed k] in
/-- The conditions fail if `π ∈ k`. -/
theorem inv_pi_mem_of_pi_mem (h : Real.pi ∈ k) : (Real.pi : ℂ)⁻¹ ∈ periodRing k :=
  mem_periodRing_of_mem (inv_mem ⟨h, by simp⟩)

end SemialgMoments.K

end
