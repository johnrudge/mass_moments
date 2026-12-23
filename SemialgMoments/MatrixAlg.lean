module

public import SemialgMoments.MatrixPair
public import SemialgMoments.PolyThms
public import SemialgMoments.AlgThm

/-!
# Polynomial matrices with algebraic coefficients on cubes

`alg_case`: suppose that `charpoly F_i = c · q_i` with `c ∈ ℂ[λ]` and that no `q_i` has a constant
root. Then every `a` is an eigenvalue of `F_i(x)` of the same multiplicity (that of `a` in `c`) for
all `i` and almost all `x`. If the generating function of the `Σ_i ∫ tr(F_i^m) h_i` is algebraic and
`Σ_i ∫ h_i ≠ 0`, then `deg c ≥ k`.
-/

open MeasureTheory Set OAI.NumberTheory.Transcendence Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments.Mat

variable {k n r : ℕ}

theorem rootMultiplicity_evM {F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)}
    {c : Polynomial ℂ} {q : Polynomial (MvPolynomial (Fin n) ℂ)}
    (h1 : F.charpoly = c.map MvPolynomial.C * q) (a : ℂ)
    (h2 : q.eval (MvPolynomial.C a) ≠ 0) :
    ∀ᵐ x : Fin n → ℝ, (evM F x).charpoly.rootMultiplicity a = c.rootMultiplicity a := by
  filter_upwards [ae_evR_ne_zero h2] with x hx
  have h3 : (evM F x).charpoly = c * q.map (evH x) := by
    rw [charpoly_evM, h1, Polynomial.map_mul, Polynomial.map_map]
    congr 1
    have : (evH x).comp MvPolynomial.C = RingHom.id ℂ := by ext z; simp [evH]
    rw [this, Polynomial.map_id]
  have h4 : (q.map (evH x)).eval a ≠ 0 := by
    have h5 : (q.map (evH x)).eval (evH x (MvPolynomial.C a)) =
        evH x (q.eval (MvPolynomial.C a)) := Polynomial.eval_map_apply _ _
    have h6 : evH x (MvPolynomial.C a) = a := by simp [evH]
    rw [h6] at h5
    rw [h5]; exact hx
  have h7 : c * q.map (evH x) ≠ 0 := h3 ▸ (evM F x).charpoly_monic.ne_zero
  rw [h3, Polynomial.rootMultiplicity_mul h7, Polynomial.rootMultiplicity_eq_zero h4, add_zero]

/-- The semialgebraic pair of the eigenvalues. -/
def eigPair (l : Fin r → (Fin n → ℝ) → Fin k → ℂ) (h : Fin r → MvPolynomial (Fin n) ℂ)
    (hl : ∀ i j, Geo.SA ∅ fun x => l i x j) (hh : ∀ i, Geo.SA ∅ (evR (h i)))
    (hi : ∀ i j (m : ℕ), Integrable fun x => l i x j ^ m * cubeDens (h i) x) : SemialgPair where
  r := r * k
  N := fun _ => n
  f := fun p x => l (finProdFinEquiv.symm p).1 x (finProdFinEquiv.symm p).2
  g := fun p => cubeDens (h (finProdFinEquiv.symm p).1)
  semialg_f := fun _ => semialgFun_iff.2 (hl _ _)
  semialg_g := fun _ => semialgFun_iff.2 (sa_cubeDens (hh _))
  integrable := fun _ m => hi _ _ m

theorem alg_case (F : Fin r → Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ))
    (h : Fin r → MvPolynomial (Fin n) ℂ)
    (hF : ∀ i a b s, (F i a b).coeff s ∈ KZ.Qbar) (hh : ∀ i s, (h i).coeff s ∈ KZ.Qbar)
    {c : Polynomial ℂ} (q : Fin r → Polynomial (MvPolynomial (Fin n) ℂ))
    (h1 : ∀ i, (F i).charpoly = c.map MvPolynomial.C * q i)
    (h2 : ∀ i a, (q i).eval (MvPolynomial.C a) ≠ 0)
    (hM : ∑ i, ∫ x in Icc (0 : Fin n → ℝ) 1, evR (h i) x ≠ 0)
    (hQ : ∀ m, cubeMom F h m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk (cubeMom F h))) : k ≤ c.natDegree := by
  classical
  choose l hl hlF using fun i => exists_sa_eig (S := ∅) (evM (F i)) fun a b => sa_evR (hF i a b)
  have hlm := fun i j => measurable_of_sa (hl i j)
  have hhs := fun i => sa_evR (hh i)
  set P := eigPair l h hl hhs fun i j m => integrable_eig (hlm i) (hlF i) (h i) j m with hP
  set M := ∑ i, ∫ x in Icc (0 : Fin n → ℝ) 1, evR (h i) x with hMdef
  have hmom : P.moment = cubeMom F h := by
    funext m
    change ∑ p : Fin (r * k), ∫ x, l (finProdFinEquiv.symm p).1 x (finProdFinEquiv.symm p).2 ^ m *
      cubeDens (h (finProdFinEquiv.symm p).1) x = _
    rw [Equiv.sum_comp finProdFinEquiv.symm fun p : Fin r × Fin k =>
      ∫ x, l p.1 x p.2 ^ m * cubeDens (h p.1) x, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => sum_eig (hlm i) (hlF i) (h i) m
  have hmass : ∀ a, P.mass {a} = c.rootMultiplicity a * M := by
    intro a
    change ∑ p : Fin (r * k), ∫ x in (fun x => l (finProdFinEquiv.symm p).1 x
      (finProdFinEquiv.symm p).2) ⁻¹' {a}, cubeDens (h (finProdFinEquiv.symm p).1) x = _
    rw [Equiv.sum_comp finProdFinEquiv.symm fun p : Fin r × Fin k =>
      ∫ x in (fun x => l p.1 x p.2) ⁻¹' {a}, cubeDens (h p.1) x, Fintype.sum_prod_type, hMdef,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      mass_eig (hlm i) (hlF i) (h i) a _ (rootMultiplicity_evM (h1 i) a (h2 i a))
  have hM0 : cubeMom F h 0 = k * M := by
    rw [cubeMom, hMdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    congr 1; ext x
    simp [evR, Matrix.trace_one]
  by_cases hk : k = 0
  · simp [hk]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hMQ : M ∈ KZ.Qbar := by
    have h3 := mul_mem (inv_mem (natCast_mem KZ.Qbar k)) (hM0 ▸ hQ 0)
    rwa [inv_mul_cancel_left₀ hk0] at h3
  obtain ⟨S, e, h3, -, h4⟩ := theorem_alg_i P (fun m => by rw [hmom]; exact hQ m)
    (by rw [hmom]; exact halg)
  have h5 : ∀ a ∈ S, e a = c.rootMultiplicity a * M := by
    intro a ha
    obtain ⟨-, h6, h7⟩ := h3 a ha
    rw [hmass] at h7
    exact sub_eq_zero.1 (eq_zero_of_piP
      (sub_mem h6 (mul_mem (natCast_mem KZ.Qbar _) hMQ)) h7)
  have h6 := h4 0
  simp only [pow_zero, mul_one] at h6
  rw [hmom, hM0, Finset.sum_congr rfl h5, ← Finset.sum_mul] at h6
  have h7 : k = ∑ a ∈ S, c.rootMultiplicity a := by exact_mod_cast mul_right_cancel₀ hM h6
  calc k = ∑ a ∈ S, c.roots.count a := by rw [h7]; simp [Polynomial.count_roots]
    _ ≤ c.roots.card := by
        have := Multiset.sum_count_eq_card (s := S ∪ c.roots.toFinset) (m := c.roots)
          fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.2 ha)
        rw [← this]
        exact Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ ≤ _ := c.card_roots'

end SemialgMoments.Mat

end
