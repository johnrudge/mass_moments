module

public import SemialgMoments.K.Main
public import SemialgMoments.Main

/-!
# Special cases: `k = ℝ_alg` and `k = ℝ`

* For `k = ℝ_alg` (`Problem26.KZ.RealAlg`, the real algebraic numbers) the definitions of `K/Defs`
  agree with those of `SemialgMoments.Defs` and `Problem26.KZPeriods`: `adjoinI_realAlg`,
  `mem_periodRing_realAlg`, `piP_realAlg`, `semialgSet_realAlg`, `semialgFun_realAlg`, `pairEquiv`.
  So Theorems 1.2, … of `SemialgMoments.Main` are the special case; see `main_thm_1_2` and the
  examples after it. The field satisfies `1/π ∉ 𝒫_k` (`inv_pi_not_mem_realAlg`).
* For `k = ℝ` one has `𝒫_k = ℂ` (`periodRing_top`).
-/

open MeasureTheory Set Problem26
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.K

/-! ## The real algebraic numbers -/

theorem mem_realAlg {x : ℝ} : x ∈ KZ.RealAlg ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff

instance : IsRealClosed KZ.RealAlg := isRealClosed_iff.2 fun x hx => by
  have : Algebra.IsAlgebraic ℚ KZ.RealAlg := inferInstance
  exact mem_realAlg.2 (hx.restrictScalars ℚ)

/-- `ℝ_alg` is contained in every real closed `k`. -/
theorem realAlg_le (k : IntermediateField ℚ ℝ) [IsRealClosed k] : KZ.RealAlg ≤ k := fun _ hx =>
  mem_of_isAlgebraic ((mem_realAlg.1 hx).tower_top k)

theorem sa_realAlg_iff {X Y : Type*} [Geo.SACoord X] [Geo.SACoord Y] {f : X → Y} :
    Geo.SA (KZ.RealAlg : Set ℝ) f ↔ Geo.SA ∅ f :=
  ⟨fun h => h.change_coeff fun _ hx => Geo.SA.real_alg (mem_realAlg.1 hx), fun h => h.of_empty⟩

theorem semialgSet_realAlg {n : ℕ} {A : Set (Fin n → ℝ)} :
    SemialgSet KZ.RealAlg A ↔ SemialgMoments.SemialgSet A := by
  rw [semialgSet_iff, SemialgMoments.semialgSet_iff, sa_realAlg_iff]

theorem semialgFun_realAlg {n : ℕ} {f : (Fin n → ℝ) → ℂ} :
    SemialgFun KZ.RealAlg f ↔ SemialgMoments.SemialgFun f := by
  rw [semialgFun_iff, SemialgMoments.semialgFun_iff, sa_realAlg_iff]

/-- `ℝ_alg(i) = ℚ̄`. -/
theorem adjoinI_realAlg : adjoinI KZ.RealAlg = KZ.Qbar := by
  ext z
  constructor
  · intro h
    exact mem_algebraicClosure_iff.2 (Geo.SA.const_complex_empty_iff.1
      (sa_realAlg_iff.1 (const_adjoinI h)))
  · intro h
    exact adjoinI_of_isAlgebraic ((mem_algebraicClosure_iff.1 h).tower_top _)

/-- `𝒫_k = 𝒫` for `k = ℝ_alg`. -/
theorem mem_periodRing_realAlg {z : ℂ} : z ∈ periodRing KZ.RealAlg ↔ z ∈ Problem26.KZ.periodRing := by
  refine ⟨fun hz => ?_, periodRing_qbar_le⟩
  obtain ⟨n, f, hf, h⟩ := exists_integrates hz
  rw [P26ThmZBridge.periodRing_eq, ← h.2]
  exact KZ.integral_mem_periodRing (sa_realAlg_iff.1 hf) h.1

theorem piP_realAlg {c : ℂ} : piP KZ.RealAlg c ↔ SemialgMoments.piP c :=
  exists_congr fun _ => and_congr_left' mem_periodRing_realAlg

/-- Semialgebraic pairs over `ℝ_alg` are the semialgebraic pairs of `SemialgMoments.Defs`. -/
def pairEquiv : SemialgMoments.SemialgPair ≃ SemialgPair KZ.RealAlg where
  toFun P := ⟨P.r, P.N, P.f, P.g, fun i => semialgFun_realAlg.2 (P.semialg_f i),
    fun i => semialgFun_realAlg.2 (P.semialg_g i), P.integrable⟩
  invFun P := ⟨P.r, P.N, P.f, P.g, fun i => semialgFun_realAlg.1 (P.semialg_f i),
    fun i => semialgFun_realAlg.1 (P.semialg_g i), P.integrable⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairEquiv_moment (P : SemialgMoments.SemialgPair) : (pairEquiv P).moment = P.moment := rfl
theorem pairEquiv_mass (P : SemialgMoments.SemialgPair) : (pairEquiv P).mass = P.mass := rfl

/-- `1/π ∉ 𝒫_k` for `k = ℝ_alg`. -/
theorem inv_pi_not_mem_realAlg : (Real.pi : ℂ)⁻¹ ∉ periodRing KZ.RealAlg := fun h =>
  SemialgMoments.inv_pi_not_mem (mem_periodRing_realAlg.1 h)

/-- `SemialgMoments.Main.thm_1_2` is the case `k = ℝ_alg` of `thm_1_2`. -/
theorem main_thm_1_2 (P : SemialgMoments.SemialgPair) (h : ∃ m₀, ∀ m ≥ m₀, P.moment m = 0) :
    SemialgMoments.piP (P.mass {0}ᶜ) ∧ (∀ a ≠ 0, SemialgMoments.piP (P.mass {a})) ∧
      ∀ j ≥ 1, SemialgMoments.piP (P.moment j) := by
  simp only [← piP_realAlg]
  exact thm_1_2 (pairEquiv P) h

/-- The same for `SemialgMoments.Main.thm_1_4`. -/
example (P : SemialgMoments.SemialgPair) (r : RatFunc ℂ) (h : P.GermIs r) :
    (∀ a, r.denom.eval a = 0 → a ∈ KZ.Qbar) ∧
    ∀ a c, IsPrincipalPart (fun s => r.eval (RingHom.id ℂ) s) a c →
      SemialgMoments.piP (c 0 - P.mass {a}) ∧ ∀ k ≥ 1, SemialgMoments.piP (c k) := by
  simp only [← piP_realAlg, ← adjoinI_realAlg]
  exact thm_1_4 (pairEquiv P) r h

/-- The same for `SemialgMoments.Main.thm_1_8_algebraic`. -/
example (P : SemialgMoments.SemialgPair) : IsAlgebraic ℚ (limsupRoot P.moment) :=
  mem_realAlg.1 (thm_1_8' (pairEquiv P))

/-- Theorem 1.6 for `k = ℝ_alg`, without hypothesis on `π`. -/
theorem thm_1_6_realAlg (P : SemialgPair KZ.RealAlg)
    (hm : ∀ m, P.moment m ∈ adjoinI KZ.RealAlg)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)) :
    ∃ c : adjoinI KZ.RealAlg →₀ adjoinI KZ.RealAlg,
      (∀ m, P.moment m = c.sum fun a b => (b : ℂ) * (a : ℂ) ^ m) ∧
      ∀ a : adjoinI KZ.RealAlg, piP KZ.RealAlg (c a - P.mass {(a : ℂ)}) :=
  thm_1_6 inv_pi_not_mem_realAlg P hm halg

/-! ## The real numbers -/

instance : IsRealClosed (⊤ : IntermediateField ℚ ℝ) :=
  isRealClosed_iff.2 fun _ _ => IntermediateField.mem_top

/-- `𝒫_ℝ = ℂ`. -/
theorem periodRing_top : periodRing (⊤ : IntermediateField ℚ ℝ) = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_periodRing_of_mem
    ⟨IntermediateField.mem_top, IntermediateField.mem_top⟩

end SemialgMoments.K

end
