module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The projective dimension theorem

`q` homogeneous forms of positive degree in `l > q` variables over `ℂ` have a common nontrivial
zero.  It is used for the finite determination of a polynomial by its moments.

The proof is the classical one.  If the forms had no common nontrivial zero, the maximal ideal
`𝔪` at the origin would be minimal over an ideal with `q` generators, so Krull's height theorem
would give `ht 𝔪 ≤ q`; but `ht 𝔪 = l`.

The height of `𝔪` is obtained here without any transport along `MvPolynomial.finSuccEquiv`:
the maps `killVars j`, which kill the first `j` variables, have prime kernels forming a strictly
increasing chain of length `l` ending at `𝔪`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MvPolynomial

variable (l : ℕ)

/-- The endomorphism of `ℂ[x₀,…,x_{l-1}]` that sends the first `j` variables to `0` and fixes
the rest. -/
def killVars (j : ℕ) : MvPolynomial (Fin l) ℂ →+* MvPolynomial (Fin l) ℂ :=
  eval₂Hom C (fun i => if (i : ℕ) < j then 0 else X i)

@[simp] theorem killVars_X (j : ℕ) (i : Fin l) :
    killVars l j (X i) = if (i : ℕ) < j then 0 else X i := by
  simp [killVars]

@[simp] theorem killVars_C (j : ℕ) (r : ℂ) : killVars l j (C r) = C r := by
  simp [killVars]

/-- Killing the first `j+1` variables factors through killing the first `j`. -/
theorem killVars_succ (j : ℕ) :
    killVars l (j + 1)
      = (eval₂Hom C (fun i : Fin l => if (i : ℕ) = j then 0 else X i)).comp (killVars l j) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i
    simp only [RingHom.coe_comp, Function.comp_apply, killVars_X]
    by_cases h1 : (i : ℕ) < j
    · have h3 : (i : ℕ) < j + 1 := by omega
      simp [h1, h3]
    · by_cases h2 : (i : ℕ) = j
      · have h3 : (i : ℕ) < j + 1 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ ((i : ℕ) < j + 1) := by omega
        simp [h1, h2, h3]

instance ker_killVars_isPrime (j : ℕ) : (RingHom.ker (killVars l j)).IsPrime :=
  RingHom.ker_isPrime _

theorem ker_killVars_mono (j : ℕ) :
    RingHom.ker (killVars l j) ≤ RingHom.ker (killVars l (j + 1)) := by
  intro p hp
  rw [RingHom.mem_ker] at hp ⊢
  rw [killVars_succ, RingHom.comp_apply, hp, map_zero]

theorem ker_killVars_lt {j : ℕ} (hj : j < l) :
    RingHom.ker (killVars l j) < RingHom.ker (killVars l (j + 1)) := by
  refine lt_of_le_of_ne (ker_killVars_mono l j) ?_
  intro hcon
  have hmem : (X ⟨j, hj⟩ : MvPolynomial (Fin l) ℂ) ∈ RingHom.ker (killVars l (j + 1)) := by
    rw [RingHom.mem_ker, killVars_X]
    simp
  rw [← hcon, RingHom.mem_ker, killVars_X] at hmem
  simp only [Fin.val_mk, lt_self_iff_false, if_false] at hmem
  exact (MvPolynomial.X_ne_zero (R := ℂ) (⟨j, hj⟩ : Fin l)) hmem

/-- The strictly increasing chain of primes `ker (killVars 0) < ⋯ < ker (killVars l)`. -/
def killChain : LTSeries (PrimeSpectrum (MvPolynomial (Fin l) ℂ)) where
  length := l
  toFun := fun j => ⟨RingHom.ker (killVars l (j : ℕ)), ker_killVars_isPrime l _⟩
  step := fun i => by
    have h : (i : ℕ) < l := i.isLt
    exact ker_killVars_lt l h

/-- **The maximal ideal at the origin has height at least `l`.** -/
theorem le_height_ker_killVars :
    (l : ℕ∞) ≤ (RingHom.ker (killVars l l)).height := by
  have h := Order.length_le_height_last (p := killChain l)
  have hlast : (killChain l).last
      = (⟨RingHom.ker (killVars l l), ker_killVars_isPrime l l⟩ :
          PrimeSpectrum (MvPolynomial (Fin l) ℂ)) := by
    simp [killChain, RelSeries.last]
  rw [hlast, ← PrimeSpectrum.height_eq_orderHeight] at h
  simpa [killChain] using h

/-- Killing all `l` variables is `C ∘ eval 0`. -/
theorem killVars_self :
    killVars l l = (C : ℂ →+* MvPolynomial (Fin l) ℂ).comp (eval (0 : Fin l → ℂ)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; simp [i.isLt]

theorem ker_killVars_self :
    RingHom.ker (killVars l l) = RingHom.ker (eval (0 : Fin l → ℂ)) := by
  rw [killVars_self]
  ext p
  simp [RingHom.mem_ker, MvPolynomial.C_eq_zero]

/-- **The maximal ideal at the origin of `ℂ[x₀,…,x_{l-1}]` has height at least `l`.** -/
theorem le_height_ker_eval_zero :
    (l : ℕ∞) ≤ (RingHom.ker (eval (0 : Fin l → ℂ))).height := by
  rw [← ker_killVars_self]
  exact le_height_ker_killVars l

/-- If the origin is the only common zero of the `F i`, the radical of the ideal they generate
is the maximal ideal at the origin.  This is the Nullstellensatz step, shared by the projective
dimension theorem and the certificate below. -/
theorem radical_span_eq_ker {q : ℕ} (F : Fin q → MvPolynomial (Fin l) ℂ)
    (hF0 : ∀ i, eval (0 : Fin l → ℂ) (F i) = 0)
    (hno : ∀ v : Fin l → ℂ, (∀ i, eval v (F i) = 0) → v = 0) :
    (Ideal.span (Set.range F)).radical = RingHom.ker (eval (0 : Fin l → ℂ)) := by
  classical
  have hzl : MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range F)) = {0} := by
    ext v
    simp only [Set.mem_singleton_iff, MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro hv
      refine hno v fun i => ?_
      have := hv (F i) (Ideal.subset_span ⟨i, rfl⟩)
      simpa using this
    · rintro rfl p hp
      induction hp using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; simpa using hF0 i
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hzl]
  ext p
  simp [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker]

/-- **The projective dimension theorem.**  Any `q` polynomials in `l > q` variables over `ℂ`
that all vanish at the origin have a common zero other than the origin. -/
theorem exists_ne_zero_common_zero {q : ℕ} (hq : q < l)
    (F : Fin q → MvPolynomial (Fin l) ℂ)
    (hF0 : ∀ i, eval (0 : Fin l → ℂ) (F i) = 0) :
    ∃ v : Fin l → ℂ, v ≠ 0 ∧ ∀ i, eval v (F i) = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hno : ∀ v : Fin l → ℂ, (∀ i, eval v (F i) = 0) → v = 0 := by
    intro v hv
    by_contra hv0
    obtain ⟨i, hi⟩ := hcon v hv0
    exact hi (hv i)
  set m : Ideal (MvPolynomial (Fin l) ℂ) := RingHom.ker (eval (0 : Fin l → ℂ)) with hm
  have hmprime : m.IsPrime := by rw [hm]; exact RingHom.ker_isPrime _
  set S : Finset (MvPolynomial (Fin l) ℂ) := Finset.image F Finset.univ with hS
  have hspan : Ideal.span (S : Set (MvPolynomial (Fin l) ℂ)) = Ideal.span (Set.range F) := by
    congr 1
    rw [hS, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hrad : (Ideal.span (S : Set (MvPolynomial (Fin l) ℂ))).radical = m := by
    rw [hspan]; exact radical_span_eq_ker l F hF0 hno
  have hmem : m ∈ (Ideal.span (S : Set (MvPolynomial (Fin l) ℂ))).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hrad]
    have h1 : m.minimalPrimes = {m} := Ideal.minimalPrimes_eq_subsingleton_self
    rw [h1]
    exact rfl
  have hkrull : m.height ≤ S.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmem
  have hcard : S.card ≤ q := le_trans (Finset.card_image_le) (by simp)
  have hlow : (l : ℕ∞) ≤ m.height := le_height_ker_eval_zero l
  have hle : (l : ℕ∞) ≤ (q : ℕ∞) := le_trans hlow (le_trans hkrull (by exact_mod_cast hcard))
  have : l ≤ q := by exact_mod_cast hle
  omega

/-- **The projective Nullstellensatz certificate.**  If finitely many polynomials vanishing at
the origin have no other common zero, then some power of the maximal ideal at the origin lies in
the ideal they generate: every form of high enough degree is a combination of them. -/
theorem exists_pow_ker_le_span {q : ℕ} (F : Fin q → MvPolynomial (Fin l) ℂ)
    (hF0 : ∀ i, eval (0 : Fin l → ℂ) (F i) = 0)
    (hno : ∀ v : Fin l → ℂ, (∀ i, eval v (F i) = 0) → v = 0) :
    ∃ D : ℕ, (RingHom.ker (eval (0 : Fin l → ℂ))) ^ D ≤ Ideal.span (Set.range F) := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ ?_
  · rw [radical_span_eq_ker l F hF0 hno]
  · exact IsNoetherian.noetherian _

end SemialgMoments

end
end
