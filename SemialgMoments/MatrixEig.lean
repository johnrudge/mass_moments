module

public import SemialgMoments.Bridge
public import SemialgMoments.PolyDefs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Eigenvalues of matrices of semialgebraic functions

* `trace_pow_eq_sum`: if `charpoly B = ∏ (X - l_j)`, then `tr(B^m) = Σ l_j^m`.
* `exists_sa_eig`: a matrix of semialgebraic functions has semialgebraic eigenvalue functions
  (ordered lexicographically), for any set of parameters.
* `exists_bound_eig`: the eigenvalues of a continuous matrix function are bounded on compact sets.
-/

open Polynomial OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.Mat

variable {k : ℕ}

/-! ## Traces of powers -/

theorem det_aeval_prod (B : Matrix (Fin k) (Fin k) ℂ) {l : Fin k → ℂ}
    (h : B.charpoly = ∏ j, (X - C (l j))) (s : Multiset ℂ) :
    (aeval B (s.map fun a => X - C a).prod).det = ∏ j, (s.map fun a => l j - a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, ih,
      Finset.prod_mul_distrib]
    congr 1
    have h1 := congrArg (eval a) h
    rw [Matrix.eval_charpoly, eval_prod] at h1
    simp only [eval_sub, eval_X, eval_C] at h1
    have h2 : aeval B (X - C a) = -(Matrix.scalar (Fin k) a - B) := by
      rw [map_sub, aeval_X, aeval_C, neg_sub]; rfl
    rw [h2, Matrix.det_neg, h1, Fintype.card_fin]
    have h3 : ∀ j, l j - a = -1 * (a - l j) := fun j => by ring
    simp only [h3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem roots_prod (l : Fin k → ℂ) :
    (∏ j, (X - C (l j))).roots = Finset.univ.val.map l := by
  have := roots_multiset_prod_X_sub_C (Finset.univ.val.map l)
  rwa [Multiset.map_map] at this

theorem trace_pow_eq_sum (B : Matrix (Fin k) (Fin k) ℂ) {l : Fin k → ℂ}
    (h : B.charpoly = ∏ j, (X - C (l j))) (m : ℕ) : (B ^ m).trace = ∑ j, l j ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hc : (B ^ m).charpoly = ∏ j, (X - C (l j ^ m)) := by
    refine Polynomial.funext fun t => ?_
    have hmon : (X ^ m - C t : ℂ[X]).Monic := monic_X_pow_sub_C t hm.ne'
    have hs := (IsAlgClosed.splits (X ^ m - C t : ℂ[X])).eq_prod_roots_of_monic hmon
    have h1 := det_aeval_prod B h (X ^ m - C t : ℂ[X]).roots
    rw [← hs] at h1
    have h2 : ∀ j, (((X ^ m - C t : ℂ[X]).roots).map fun a => l j - a).prod = l j ^ m - t := by
      intro j
      have h3 := congrArg (eval (l j)) hs
      rw [eval_multiset_prod, Multiset.map_map] at h3
      simp only [Function.comp_def, eval_sub, eval_X, eval_C, eval_pow] at h3
      exact h3.symm
    have h4 : aeval B (X ^ m - C t) = -(Matrix.scalar (Fin k) t - B ^ m) := by
      rw [map_sub, map_pow, aeval_X, aeval_C, neg_sub]; rfl
    simp only [h2] at h1
    rw [h4, Matrix.det_neg, Fintype.card_fin] at h1
    rw [Matrix.eval_charpoly, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    have h5 : ∀ j, t - l j ^ m = -1 * (l j ^ m - t) := fun j => by ring
    simp only [h5, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← h1]
    rw [← mul_assoc, ← mul_pow]; simp
  rw [Matrix.trace_eq_sum_roots_charpoly, hc, roots_prod]
  rfl

theorem exists_eig (B : Matrix (Fin k) (Fin k) ℂ) :
    ∃ l : Fin k → ℂ, B.charpoly = ∏ j, (X - C (l j)) := by
  have hs := (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic B.charpoly_monic
  have hc : B.charpoly.roots.card = k := by
    rw [← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  obtain ⟨L, hL⟩ := Quot.exists_rep B.charpoly.roots
  have hL : (L : Multiset ℂ) = B.charpoly.roots := hL
  have hl : L.length = k := by rw [← hc, ← hL]; rfl
  subst hl
  refine ⟨L.get, ?_⟩
  conv_lhs => rw [hs, ← hL]
  rw [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get L]
  rw [List.map_ofFn]; rfl

/-! ## Semialgebraic eigenvalues -/

/-- The lexicographic order of `ℂ` by real and imaginary parts. -/
def lx (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

theorem lx_injective : Function.Injective lx := fun a b h => by
  have h : (a.re, a.im) = (b.re, b.im) := toLex.injective h
  exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem lx_le {a b : ℂ} : lx a ≤ lx b ↔ a.re < b.re ∨ a.re = b.re ∧ a.im ≤ b.im :=
  Prod.Lex.toLex_le_toLex

theorem exists_sorted_eig (B : Matrix (Fin k) (Fin k) ℂ) :
    ∃ l : Fin k → ℂ, B.charpoly = ∏ j, (X - C (l j)) ∧ Monotone (lx ∘ l) := by
  obtain ⟨l, hl⟩ := exists_eig B
  refine ⟨l ∘ Tuple.sort (lx ∘ l), ?_, Tuple.monotone_sort (lx ∘ l)⟩
  rw [hl]
  exact (Equiv.prod_comp (Tuple.sort (lx ∘ l)) fun j => X - C (l j)).symm

theorem sorted_unique {l l' : Fin k → ℂ}
    (h : ∏ j, (X - C (l j)) = ∏ j, (X - C (l' j))) (hl : Monotone (lx ∘ l))
    (hl' : Monotone (lx ∘ l')) : l = l' := by
  have h1 := congrArg roots h
  rw [roots_prod, roots_prod] at h1
  have h3 : ∀ f : Fin k → ℂ, (Finset.univ.val.map f : Multiset ℂ) = (List.ofFn f : Multiset ℂ) :=
    fun f => Fin.univ_val_map f
  rw [h3, h3, Multiset.coe_eq_coe] at h1
  have h4 := h1.map lx
  rw [List.map_ofFn, List.map_ofFn] at h4
  have h2 : lx ∘ l = lx ∘ l' := List.ofFn_injective
    (h4.eq_of_pairwise' hl.sortedLE_ofFn.pairwise hl'.sortedLE_ofFn.pairwise)
  exact funext fun j => lx_injective (congrFun h2 j)

/-- **Semialgebraic eigenvalues**, for an arbitrary set `S` of parameters. -/
theorem exists_sa_eig {S : Set ℝ} {Z : Type*} [Geo.SACoord Z]
    (B : Z → Matrix (Fin k) (Fin k) ℂ) (hB : ∀ i j, Geo.SA S fun x => B x i j) :
    ∃ l : Z → Fin k → ℂ, (∀ j, Geo.SA S fun x => l x j) ∧
      ∀ x, (B x).charpoly = ∏ j, (X - C (l x j)) := by
  choose l hl hm using fun x => exists_sorted_eig (B x)
  refine ⟨l, ?_, hl⟩
  let D : Z × ℂ → ℂ := fun p => ∑ σ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
    ∏ i, ((if σ i = i then p.2 else 0) - B p.1 (σ i) i)
  have hD : ∀ x t, (B x).charpoly.eval t = D (x, t) := fun x t => by
    rw [Matrix.eval_charpoly, Matrix.det_apply']
    simp only [D, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hDs : Geo.SA S D := by simp only [D]; sadef
  have key : Geo.SA S l := by
    refine Geo.SA.of_unique (p := fun x y => (∀ t, D (x, t) = ∏ j, (t - y j)) ∧
      ∀ i j, i ≤ j → ((y i).re < (y j).re ∨ (y i).re = (y j).re ∧ (y i).im ≤ (y j).im)) ?_ ?_ ?_
    · sadef
    · intro x
      refine ⟨fun t => ?_, fun i j hij => lx_le.1 (hm x hij)⟩
      rw [← hD, hl, eval_prod]; simp
    · rintro x y ⟨h1, h2⟩
      refine sorted_unique ?_ (hm x) fun i j hij => lx_le.2 (h2 i j hij)
      rw [← hl]
      refine Polynomial.funext fun t => ?_
      rw [hD, h1, eval_prod]; simp
  exact fun j => key.app j

/-! ## Boundedness -/

theorem exists_bound_eig {Z : Type*} [TopologicalSpace Z] {K : Set Z} (hK : IsCompact K)
    {B : Z → Matrix (Fin k) (Fin k) ℂ} (hB : Continuous B) :
    ∃ R : ℝ, ∀ x ∈ K, ∀ z, (B x).charpoly.IsRoot z → ‖z‖ ≤ R := by
  let _ := Matrix.linftyOpNormedRing (n := Fin k) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin k) (R := ℂ) (α := ℂ)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hB.continuousOn
  refine ⟨R * ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖, fun x hx z hz => ?_⟩
  exact (spectrum.norm_le_norm_mul_of_mem (Matrix.mem_spectrum_of_isRoot_charpoly hz)).trans
    (by gcongr; exact hR x hx)

end SemialgMoments.Mat

end
