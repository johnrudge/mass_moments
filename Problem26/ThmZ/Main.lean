module

public import Problem26.ThmZ.BoxReduction
public import Problem26.ThmZ.World
public import Problem26.ThmZ.OneChart
public import Problem26.ThmZ.MonoUnitProof
public import Problem26.KZPeriods

/-!
# Theorem Z (`ZGen`) from the one-chart lemma

Theorem Z is the last assertion of Theorem 6.5 of the paper.

* `zGen_mathlib : ZGenMathlib`: Theorem Z with the Mathlib-only ring `Problem26.KZ.periodRing`. This
  is the form used in `Problem26.Final`; `ZGenMathlib` is the same statement as `Problem26.ZGen`.
* `zGen : ZGen`: the same with OAI's ring. It is not used elsewhere.
* `zGen_of_monoUnit : (∀ N, MonoUnit N) → ZGen` and `zGen_mathlib_of_monoUnit`: the reduction to one
  chart in explicit monomial × unit form. The hypothesis is `monoUnit` (`MonoUnitProof.lean`).
* `zGen_of_oneChartGen : (∀ N, OneChartGen N) → ZGen`: the reduction to the one-chart lemma
  `OneChartGen`. The variant `zGen_mathlib_of_oneChartGen` is not used elsewhere.

`P26ThmZBridge` repeats the comparison of the two rings from `Problem26/Main.lean`.
-/

@[expose] public section

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology

theorem zRep_of_oneChartGen {N : ℕ} (h : OneChartGen N) : ZRep N :=
  zRep_of_boxRep (boxRep_of_oneChartGen h)

theorem zGen_of_oneChartGen (h : ∀ N, OneChartGen N) : ZGen :=
  zGen_of_zRep fun N => zRep_of_oneChartGen (h N)

/-- `ZGen` from the explicit monomial × unit one-chart lemma. -/
theorem zGen_of_monoUnit (h : ∀ N, MonoUnit N) : ZGen :=
  zGen_of_oneChartGen fun N => oneChartGen_of_monoUnit (h N)

end Problem26.ThmZ

namespace P26ThmZBridge

open OAI.NumberTheory.Transcendence

theorem ev_eq_aeval {n : ℕ} (P : MvPolynomial (Fin n) Problem26.KZ.RealAlg) (x : Fin n → ℝ) :
    Problem26.KZ.ev P x = MvPolynomial.aeval x P := by
  simp [Problem26.KZ.ev, MvPolynomial.eval_map, MvPolynomial.aeval_def]

theorem domain_eq {n : ℕ} (p : KZ.Presentation n) :
    Problem26.KZ.Domain p.region = p.domain := by
  ext x
  simp only [Problem26.KZ.Domain, KZ.Presentation.domain, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_prop]
  refine exists_congr fun c => and_congr_right fun _ => forall_congr' fun t =>
    imp_congr_right fun _ => ?_
  rcases t with ⟨P, b⟩
  cases b <;> simp [Problem26.KZ.SignCond, ev_eq_aeval, not_lt]

theorem integrand_eq {n : ℕ} (p : KZ.Presentation n) :
    (fun x => Problem26.KZ.ev p.numerator x / Problem26.KZ.ev p.denominator x) = p.integrand := by
  funext x; simp [KZ.Presentation.integrand, ev_eq_aeval]

theorem isKZReal_iff (r : ℝ) : Problem26.KZ.IsKZReal r ↔ KZ.IsRealPeriod r := by
  constructor
  · rintro ⟨n, region, P, Q, hQ, hint, hval⟩
    have hd := domain_eq ⟨region, P, Q⟩
    have hi := integrand_eq ⟨region, P, Q⟩
    refine ⟨n, ⟨region, P, Q⟩, ⟨hQ, ?_⟩, ?_⟩
    · rw [← hd, ← hi]; exact hint
    · rw [KZ.Presentation.value, ← hd, ← hi]; exact hval
  · rintro ⟨n, p, ⟨hQ, hint⟩, hval⟩
    have hd := domain_eq p
    have hi := integrand_eq p
    refine ⟨n, p.region, p.numerator, p.denominator, hQ, ?_, ?_⟩
    · rw [hd, hi]; exact hint
    · rw [hd, hi]; exact hval

/-- The Mathlib-only period ring of `Problem26.KZPeriods` equals OAI's `KZ.periodRing`. -/
theorem periodRing_eq : Problem26.KZ.periodRing = KZ.periodRing := by
  unfold Problem26.KZ.periodRing KZ.periodRing
  congr 2
  ext r
  exact isKZReal_iff r

end P26ThmZBridge

namespace Problem26.ThmZ

open OAI.NumberTheory.Transcendence MeasureTheory Filter Topology

/-- `ZGen` with the Mathlib-only period ring `Problem26.KZ.periodRing`. -/
def ZGenMathlib : Prop :=
  ∀ (N : ℕ) (t : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → ℂ) (C w₀ : ℝ) (A : ℝ → ℂ) (L : ℂ),
    Geo.SA ∅ t → Geo.SA ∅ g → (∀ u, 0 ≤ t u ∧ t u ≤ C) → 0 < w₀ →
    Integrable (fun u => t u ^ w₀ * ‖g u‖) →
    AnalyticOnNhd ℝ A (Set.Ioi 0) →
    (∀ w, w₀ ≤ w → A w = ∫ u, ((t u ^ w : ℝ) : ℂ) * g u) →
    Tendsto (fun w : ℝ => (w : ℂ) * A w) (𝓝[>] 0) (𝓝 L) → L ∈ Problem26.KZ.periodRing

theorem zGenMathlib_of_zGen (h : ZGen) : ZGenMathlib := by
  intro N t g C w₀ A L ht hg htC hw₀ hint hA hAI hL
  rw [P26ThmZBridge.periodRing_eq]
  exact h N t g C w₀ A L ht hg htC hw₀ hint hA hAI hL

theorem zGen_mathlib_of_oneChartGen (h : ∀ N, OneChartGen N) : ZGenMathlib :=
  zGenMathlib_of_zGen (zGen_of_oneChartGen h)

/-- **Theorem Z**, with OAI's period ring. -/
theorem zGen : ZGen := zGen_of_monoUnit monoUnit

theorem zGen_mathlib_of_monoUnit (h : ∀ N, MonoUnit N) : ZGenMathlib :=
  zGenMathlib_of_zGen (zGen_of_monoUnit h)

/-- **Theorem Z**, with the Mathlib-only period ring (paper, last assertion of Theorem 6.5). -/
theorem zGen_mathlib : ZGenMathlib := zGen_mathlib_of_monoUnit monoUnit

end Problem26.ThmZ

#print axioms Problem26.ThmZ.zGen
#print axioms Problem26.ThmZ.zGen_mathlib
#print axioms Problem26.ThmZ.monoUnit
#print axioms Problem26.ThmZ.zGen_of_oneChartGen
#print axioms Problem26.ThmZ.zGen_of_monoUnit
#print axioms Problem26.ThmZ.zGen_mathlib_of_monoUnit
#print axioms Problem26.ThmZ.oneChartGen_of_monoUnit
#print axioms Problem26.ThmZ.zGen_mathlib_of_oneChartGen
#print axioms Problem26.ThmZ.PeriodRep.mem_of_tendsto
#print axioms Problem26.ThmZ.boxRep_of_oneChartGen
#print axioms Problem26.ThmZ.zRep_of_boxRep
