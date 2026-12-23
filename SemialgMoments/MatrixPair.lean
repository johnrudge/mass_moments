module

public import SemialgMoments.MatrixEig
public import SemialgMoments.Polytope

/-!
# Traces of powers of polynomial matrices on cubes

`cubeMom F h m = Σ_i ∫_{[0,1]^n} tr(F_i^m) h_i`, written in terms of measurable eigenvalue functions:
integrability (`integrable_eig`), moments (`sum_eig`) and masses (`mass_eig`).
-/

open MeasureTheory Set OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.Mat

variable {k n r : ℕ}

/-- The value of a polynomial at a real point, as a ring homomorphism. -/
def evH (x : Fin n → ℝ) : MvPolynomial (Fin n) ℂ →+* ℂ := MvPolynomial.eval fun i => (x i : ℂ)

theorem evH_apply (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℂ) : evH x p = evR p x := rfl

/-- The value of a matrix of polynomials at a real point. -/
def evM (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℝ) :
    Matrix (Fin k) (Fin k) ℂ := F.map (evH x)

theorem evR_trace_pow (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)) (m : ℕ)
    (x : Fin n → ℝ) : evR (F ^ m).trace x = (evM F x ^ m).trace := by
  rw [← evH_apply, evM, ← Matrix.map_pow, AddMonoidHom.map_trace (evH x)]

theorem charpoly_evM (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℝ) :
    (evM F x).charpoly = F.charpoly.map (evH x) := Matrix.charpoly_map _ _

theorem continuous_evM (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)) :
    Continuous (evM F) :=
  continuous_matrix fun i j => continuous_evR_poly (F i j)

/-- `Σ_i ∫_{[0,1]^n} tr(F_i^m) h_i`. -/
def cubeMom (F : Fin r → Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ))
    (h : Fin r → MvPolynomial (Fin n) ℂ) (m : ℕ) : ℂ :=
  ∑ i, ∫ x in Icc (0 : Fin n → ℝ) 1, evR ((F i ^ m).trace * h i) x

/-- The density `h 1_{[0,1]^n}`. -/
def cubeDens (h : MvPolynomial (Fin n) ℂ) : (Fin n → ℝ) → ℂ := (Icc 0 1).indicator (evR h)

theorem sa_cubeDens {S : Set ℝ} {h : MvPolynomial (Fin n) ℂ} (hh : Geo.SA S (evR h)) :
    Geo.SA S (cubeDens h) := by
  classical
  have h2 : cubeDens h = fun x => if ∀ j, 0 ≤ x j ∧ x j ≤ 1 then evR h x else 0 := by
    ext x
    simp only [cubeDens, indicator, mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply, Pi.one_apply]
  rw [h2]; sadef

theorem integrable_cubeDens (h : MvPolynomial (Fin n) ℂ) : Integrable (cubeDens h) :=
  (integrable_indicator_iff measurableSet_Icc).2
    ((continuous_evR_poly h).continuousOn.integrableOn_compact isCompact_Icc)

section

variable {F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ)} {l : (Fin n → ℝ) → Fin k → ℂ}
  (hl : ∀ j, Measurable fun x => l x j)
  (hF : ∀ x, (evM F x).charpoly = ∏ j, (Polynomial.X - Polynomial.C (l x j)))
include hl hF

theorem integrable_eig (h : MvPolynomial (Fin n) ℂ) (j : Fin k) (m : ℕ) :
    Integrable fun x => l x j ^ m * cubeDens h x := by
  obtain ⟨R, hR⟩ := exists_bound_eig (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1))
    (continuous_evM F)
  have h1 : ∀ x ∈ Icc (0 : Fin n → ℝ) 1, ‖l x j‖ ≤ R := fun x hx => hR x hx _ (by
    rw [hF, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
  refine Integrable.mono' ((integrable_cubeDens h).norm.const_mul (R ^ m))
    (((hl j).pow_const m).aestronglyMeasurable.mul (integrable_cubeDens h).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Icc (0 : Fin n → ℝ) 1
  · rw [norm_mul, norm_pow]; gcongr; exact h1 x hx
  · simp [cubeDens, hx]

theorem sum_eig (h : MvPolynomial (Fin n) ℂ) (m : ℕ) :
    ∑ j, ∫ x, l x j ^ m * cubeDens h x =
      ∫ x in Icc (0 : Fin n → ℝ) 1, evR ((F ^ m).trace * h) x := by
  rw [← integral_finsetSum _ fun j _ => integrable_eig hl hF h j m,
    ← integral_indicator measurableSet_Icc]
  congr 1
  ext x
  rw [← Finset.sum_mul, ← trace_pow_eq_sum _ (hF x), ← evR_trace_pow]
  by_cases hx : x ∈ Icc (0 : Fin n → ℝ) 1
  · rw [cubeDens, indicator_of_mem hx, indicator_of_mem hx]; simp only [evR, map_mul]
  · rw [cubeDens, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

theorem mass_eig (h : MvPolynomial (Fin n) ℂ) (a : ℂ) (μ : ℕ)
    (hμ : ∀ᵐ x : Fin n → ℝ, (evM F x).charpoly.rootMultiplicity a = μ) :
    ∑ j, ∫ x in (fun x => l x j) ⁻¹' {a}, cubeDens h x =
      μ * ∫ x in Icc (0 : Fin n → ℝ) 1, evR h x := by
  classical
  have hm : ∀ j, MeasurableSet ((fun x => l x j) ⁻¹' {a}) := fun j =>
    hl j (measurableSet_singleton a)
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finsetSum _ fun j _ => (integrable_cubeDens h).indicator (hm j),
    ← integral_indicator measurableSet_Icc, ← integral_const_mul]
  refine integral_congr_ae (hμ.mono fun x hx => ?_)
  change _ = (μ : ℂ) * cubeDens h x
  simp only [← hx]
  rw [hF, ← Polynomial.count_roots, roots_prod, Multiset.count_map]
  simp only [indicator_apply, mem_preimage, mem_singleton_iff]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  simp only [eq_comm (a := a)]
  rfl

end

end SemialgMoments.Mat

end
