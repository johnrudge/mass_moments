module

public import OAI.NumberTheory.Transcendence.Proofs.PeriodComparison
public import Problem26.Statement
public import Problem26.Claims
public import Problem26.Cheap
public import Problem26.Route

/-!
# Problem 26 from the statements of `Problem26.Claims`

* `P26Bridge.periodRing_eq`: the Mathlib-only `Problem26.KZ.periodRing` equals OAI's
  `KZ.periodRing`.
* `inv_two_pi_I_not_mem`: `(2πi)⁻¹ ∉ Problem26.KZ.periodRing`, from OAI's machine-checked
  `KZ.UnitsResult.assembled` (`π⁻¹ ∉ KZ.periodRing`; paper, Theorem 1.2).
* `problem26_of_claims (hQ : QbarReduction) (hR : ∀ n, R_KZ n) : Problem26`: the logical
  skeleton of the proof.
* `problem26_of_R_KZ`: the same with `QbarReduction` discharged; `problem26_of_R_KZ_pos` also with
  `R_KZ 0` discharged.
* `R_KZ_iff_cube`: `R_KZ n ↔ Cube n` (sanity: `R_KZ n` is exactly Problem 26 for `n`).
* `problem26_of_route`: `Problem26` from `RouteClaims n` for `n ≥ 1`. It is not used in the main
  proof, which combines `R_KZ_of_route` and `problem26_of_R_KZ_pos` in `Problem26.LayerTop`.

The hypotheses of these implications are proved in other files, and `Problem26.Final` contains the
unconditional theorem `Problem26.problem26`.

This file must be a `module` file: a non-module file importing the OAI closure exceeds
Linux's default limit `vm.max_map_count = 65530`.
-/

open MeasureTheory

@[expose] public section

namespace P26Bridge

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

/-- `1/(2πi)` is not a KZ period, stated for OAI's ring `KZ.periodRing`. -/
theorem inv_two_pi_I_not_mem_oai : ((2 * Real.pi * Complex.I : ℂ))⁻¹ ∉ KZ.periodRing := by
  intro h
  have hq : (2 * Complex.I : ℂ) ∈ KZ.periodRing := by
    have := KZ.periodRing.algebraMap_mem (⟨2 * Complex.I, Problem26.KZ.two_I_mem_Qbar⟩ : qbar)
    simpa using this
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : (Real.pi : ℂ)⁻¹ = (2 * Complex.I) * (2 * Real.pi * Complex.I)⁻¹ := by
    field_simp
  exact KZ.UnitsResult.assembled.2.2 (key ▸ mul_mem hq h)

end P26Bridge

namespace Problem26

/-- **`1/(2πi)` is not a Kontsevich–Zagier period** (Mathlib-only ring of `Problem26.KZPeriods`),
from OAI's machine-checked `KZ.UnitsResult.assembled`. -/
theorem inv_two_pi_I_not_mem : ((2 * Real.pi * Complex.I : ℂ))⁻¹ ∉ KZ.periodRing := by
  rw [P26Bridge.periodRing_eq]; exact P26Bridge.inv_two_pi_I_not_mem_oai

/-- `R_KZ n` says exactly that there is no non-constant `ℚ̄` counterexample in `n` variables. -/
theorem R_KZ_iff_noQbarCounterexample (n : ℕ) :
    R_KZ n ↔ ∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f → NonConstant f → ¬ MomentsVanish f :=
  ⟨fun h f hq hnc hm => inv_two_pi_I_not_mem (h f hq hnc hm),
   fun h f hq hnc hm => absurd hm (h f hq hnc)⟩

/-- **The skeleton.** Problem 26 for all `n` follows from the two level-1 statements. -/
theorem problem26_of_claims (hQ : QbarReduction) (hR : ∀ n, R_KZ n) : Problem26 := by
  intro n f hmom
  by_contra hf
  obtain ⟨g, hgq, hgc, hgm⟩ := hQ n f hf hmom
  exact inv_two_pi_I_not_mem (hR n g hgq hgc hgm)

/-- Problem 26 from `R_KZ` alone (`QbarReduction` is proved). -/
theorem problem26_of_R_KZ (hR : ∀ n, R_KZ n) : Problem26 :=
  problem26_of_claims qbarReduction hR

/-- Problem 26 from `R_KZ n` for `n ≥ 1` (`R_KZ 0` is proved). -/
theorem problem26_of_R_KZ_pos (hR : ∀ n, 1 ≤ n → R_KZ n) : Problem26 :=
  problem26_of_R_KZ fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact R_KZ_zero
    · exact hR n hn

/-- `R_KZ n ↔ Cube n`: `R_KZ n` is exactly Problem 26 for `n` variables. -/
theorem R_KZ_iff_cube (n : ℕ) : R_KZ n ↔ Cube n :=
  ⟨fun h => cube_of_noQbarCounterexample ((R_KZ_iff_noQbarCounterexample n).1 h), R_KZ_of_cube⟩

/-- Conversely, `Problem26` implies every `R_KZ n`: the skeleton loses nothing. -/
theorem R_KZ_of_problem26 (h : Problem26) (n : ℕ) : R_KZ n := R_KZ_of_cube (h n)

/-- Problem 26 from the level-2 statements `RouteClaims n`, `n ≥ 1`. Not used in the main proof. -/
theorem problem26_of_route (h : ∀ n, 1 ≤ n → RouteClaims n) : Problem26 :=
  problem26_of_R_KZ_pos fun n hn => Route.R_KZ_of_route (h n hn)

end Problem26

end

#print axioms OAI.NumberTheory.Transcendence.KZ.UnitsResult.assembled
#print axioms P26Bridge.periodRing_eq
#print axioms Problem26.inv_two_pi_I_not_mem
#print axioms Problem26.problem26_of_claims
#print axioms Problem26.problem26_of_R_KZ
#print axioms Problem26.problem26_of_R_KZ_pos
#print axioms Problem26.R_KZ_iff_cube
#print axioms Problem26.problem26_of_route
#print axioms Problem26.qbarReduction
#print axioms Problem26.R_KZ_zero
#print axioms Problem26.cube_zero
#print axioms Problem26.Route.R_KZ_of_route
