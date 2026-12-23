module

public import Problem26.S4.SATame

/-!
# S4: Stokes for complex constant covectors (`a · ℓ_1 ∧ … ∧ ℓ_n`), chain-rule form

`TintC Φ a ℓ u = det [ da(Φ u)(DΦ e_k) | ℓ_j(DΦ e_k) ]` (rows: directions `k`),
`FintC Φ a ℓ i ε y = a(Φ(face y)) · det [ ℓ_j(D(Φ∘face) e_k) ]`.
`stokesSA_cov`: `∫_cube TintC = bdry FintC` for continuous `SA ∅` maps.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence Geo
open scoped ContDiff

namespace Problem26.S4

variable {d n N : ℕ}

/-- Expansion of a determinant of covector values in the coordinate minors. -/
lemma det_covec (L : Fin d → ((Fin N → ℝ) →L[ℝ] ℂ)) (v : Fin d → Fin N → ℝ) :
    (Matrix.of fun k i => L i (v k)).det =
      ∑ r : Fin d → Fin N, (∏ i, L i (Pi.single (r i) 1)) * (detForm r v : ℂ) := by
  rw [← Matrix.det_transpose]
  have hrow : (Matrix.of fun k i => L i (v k)).transpose =
      fun i => ∑ m : Fin N, L i (Pi.single m 1) • (fun k => (v k m : ℂ)) := by
    funext i k
    simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [clm_apply_eq_sum (L i) (v k)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.real_smul, mul_comm]
  rw [hrow]
  change Matrix.detRowAlternating (fun i => ∑ m : Fin N, L i (Pi.single m 1) • (fun k => (v k m : ℂ))) = _
  have key := (Matrix.detRowAlternating : (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ).toMultilinearMap.map_sum
    (fun i m => L i (Pi.single m 1) • (fun k => (v k m : ℂ)))
  simp only [AlternatingMap.coe_multilinearMap] at key
  rw [key]
  refine Finset.sum_congr rfl fun r _ => ?_
  have key2 := (Matrix.detRowAlternating : (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ).toMultilinearMap.map_smul_univ
    (fun i => L i (Pi.single (r i) 1)) (fun i k => (v k (r i) : ℂ))
  simp only [AlternatingMap.coe_multilinearMap] at key2
  rw [key2, smul_eq_mul]
  congr 1
  change Matrix.det (fun i k => (v k (r i) : ℂ)) = _
  rw [detForm_apply, ← Matrix.det_transpose]
  have := RingHom.map_det Complex.ofRealHom (Matrix.of fun j i => v j (r i)).transpose
  change _ = Complex.ofRealHom _
  rw [this]
  rfl

/-- Pull-back of `d(a ℓ_1 ∧ … ∧ ℓ_n)`, single determinant. -/
def TintC (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (a : (Fin N → ℝ) → ℂ)
    (ℓ : Fin n → ((Fin N → ℝ) →L[ℝ] ℂ)) (u : Fin (n + 1) → ℝ) : ℂ :=
  (Matrix.of fun k i => (Fin.cons (fderiv ℝ a (Φ u)) ℓ : Fin (n + 1) → ((Fin N → ℝ) →L[ℝ] ℂ)) i
    (fderiv ℝ Φ u (Pi.single k 1))).det

/-- Pull-back of `a ℓ_1 ∧ … ∧ ℓ_n` to a face. -/
def FintC (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (a : (Fin N → ℝ) → ℂ)
    (ℓ : Fin n → ((Fin N → ℝ) →L[ℝ] ℂ)) (i : Fin (n + 1)) (ε : ℝ) (y : Fin n → ℝ) : ℂ :=
  a (Φ (face i ε y)) *
    (Matrix.of fun k j => ℓ j (fderiv ℝ (Φ ∘ face i ε) y (Pi.single k 1))).det

lemma tintC_eq (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (a : (Fin N → ℝ) → ℂ)
    (ℓ : Fin n → ((Fin N → ℝ) →L[ℝ] ℂ)) (u : Fin (n + 1) → ℝ) :
    TintC Φ a ℓ u = ∑ c : Fin n → Fin N, (∏ j, ℓ j (Pi.single (c j) 1)) * Tint Φ a c u := by
  rw [TintC, det_covec]
  rw [← (Fin.consEquiv (fun _ => Fin N)).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  rw [Finset.sum_comm]
  simp only [Tint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  rw [J_eq_detForm]
  have : (Fin.consEquiv (fun _ => Fin N)) (l, c) = Fin.cons l c := rfl
  rw [this]
  ring

lemma fintC_eq (Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)) (a : (Fin N → ℝ) → ℂ)
    (ℓ : Fin n → ((Fin N → ℝ) →L[ℝ] ℂ)) (i : Fin (n + 1)) (ε : ℝ) (y : Fin n → ℝ) :
    FintC Φ a ℓ i ε y = ∑ c : Fin n → Fin N, (∏ j, ℓ j (Pi.single (c j) 1)) * Fint Φ a c i ε y := by
  rw [FintC, det_covec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fint, J_eq_detForm]
  ring

/-- **Stokes for continuous `SA ∅` maps and complex constant covectors.** -/
theorem stokesSA_cov {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (hsa : SA ∅ Φ)
    (hc : ContinuousOn Φ (Cube (n + 1))) {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a)
    (ℓ : Fin n → ((Fin N → ℝ) →L[ℝ] ℂ)) :
    ∫ u in Cube (n + 1), TintC Φ a ℓ u = bdry (FintC Φ a ℓ) := by
  have hT : FaceTame Φ := goodClass_sac.faceTame ⟨hsa, hc⟩
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  simp only [tintC_eq]
  rw [integral_finsetSum _ fun c _ =>
    (hT.1.2.some.integrableOn_tint hT.1.1 ha1 c).const_mul _]
  have : FintC Φ a ℓ = fun i ε y =>
      ∑ c : Fin n → Fin N, (∏ j, ℓ j (Pi.single (c j) 1)) * Fint Φ a c i ε y := by
    funext i ε y; exact fintC_eq Φ a ℓ i ε y
  rw [this, bdry_sum _ fun c _ i ε hε =>
    (integrableOn_fint (hT.2 i ε hε) ha1.continuous c).const_mul _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, stokesSA hsa hc ha c, bdry_const_mul]

/-- Finite mass for covector determinants: `det [ℓ_i(DΦ e_k)]` is integrable. -/
lemma integrableOn_covdet {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (hT : Tame Φ)
    (L : Fin d → ((Fin N → ℝ) →L[ℝ] ℂ)) :
    IntegrableOn (fun u => (Matrix.of fun k i => L i (fderiv ℝ Φ u (Pi.single k 1))).det) (Cube d) := by
  simp only [det_covec]
  refine integrable_finsetSum _ fun r _ => ?_
  refine Integrable.const_mul ?_ _
  exact (hT.2.some.integrableOn_J r).ofReal

end Problem26.S4
