module

public import Problem26.S4.Cov
public import Problem26.Thimble.Claims
public import OAI.NumberTheory.Transcendence.Geo.SA.Points
public import OAI.NumberTheory.Transcendence.Geo.SA.Tactic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# S4: the statement `Problem26.Thimble.S4Stokes n` (paper, Proposition 11.5)

Rescale time (`R v = (T v₀, v₁, …, vₙ)`), realify `Z = (f∘P∘R, P∘R) ∈ ℂ^{n+1}` to
`Φ : ℝ^{n+1} → ℝ^{2n+2}`, take `a = X ∘ z₀` and covectors `ℓ_j = dz_{j+1}`; then `stokesSA_cov`,
Wirtinger (`dX = ∂X dz + ∂̄X dz̄`) and `df ∧ dz = 0` give the statement.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence Geo
open scoped ContDiff

namespace Problem26.S4

open Problem26.Thimble

variable {n : ℕ}

/-! ### Generic linear-algebra / calculus helpers -/

lemma fderiv_pi_apply' {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → ι → F} {v : E} (hG : DifferentiableAt ℝ G v)
    (w : E) (i : ι) : fderiv ℝ G v w i = fderiv ℝ (fun v => G v i) v w := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i).hasFDerivAt.comp v
    hG.hasFDerivAt).fderiv
  rw [show (fun v => G v i) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i) ∘ G
    from rfl, h]
  rfl

/-- Wirtinger: `X'(s) h = ∂X h + ∂̄X h̄`. -/
lemma wirtinger (X : ℂ → ℂ) (s h : ℂ) :
    fderiv ℝ X s h = (fderiv ℝ X s 1 - Complex.I * fderiv ℝ X s Complex.I) / 2 * h +
      Problem26.dbar X s * (starRingEnd ℂ) h := by
  have e : h = (h.re : ℝ) • (1 : ℂ) + (h.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, Problem26.dbar]
  conv_rhs => rw [← Complex.re_add_im h]
  simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Time rescaling -/

/-- Scale factors `(T, 1, …, 1)`. -/
def sc (T : ℝ) : Fin (n + 1) → ℝ := Fin.cons T 1

/-- `R v = (T v₀, v₁, …, vₙ)`. -/
def Rs (T : ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun k => sc T k • ContinuousLinearMap.proj k

lemma Rs_apply (T : ℝ) (v : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : Rs T v k = sc T k * v k := rfl

lemma sc_pos {T : ℝ} (hT : 0 < T) (k : Fin (n + 1)) : 0 < sc T k := by
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [sc, hT]

lemma Rs_single (T : ℝ) (k : Fin (n + 1)) :
    Rs T (Pi.single k 1) = sc T k • Pi.single k 1 := by
  funext k'
  simp only [Rs_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

lemma Rs_det (T : ℝ) : (Rs (n := n) T).det = T := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  have : LinearMap.toMatrix' (Rs (n := n) T : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      Matrix.diagonal (sc T) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change Rs T (Pi.single j 1) i = _
    rw [Rs_single, Matrix.diagonal_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp_all
  rw [this, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [sc]

lemma Rs_image {T : ℝ} (hT : 0 < T) : Rs T '' Cube (n + 1) = box n T := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · simpa [Rs_apply] using mul_nonneg (sc_pos hT k).le (hv.1 k)
    · have := mul_le_mul_of_nonneg_left (hv.2 k) (sc_pos hT k).le
      simp only [Pi.one_apply, mul_one] at this
      rw [Rs_apply]
      refine le_trans this ?_
      refine Fin.cases ?_ (fun j => ?_) k <;> simp [sc]
  · intro hu
    refine ⟨fun k => u k / sc T k, ⟨fun k => ?_, fun k => ?_⟩, ?_⟩
    · exact div_nonneg (hu.1 k) (sc_pos hT k).le
    · rw [Pi.one_apply, div_le_one (sc_pos hT k)]
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa [sc] using hu.2 0
      · simpa [sc] using hu.2 j.succ
    · funext k
      rw [Rs_apply, mul_div_cancel₀ _ (sc_pos hT k).ne']

lemma Rs_injective {T : ℝ} (hT : 0 < T) : Function.Injective (Rs (n := n) T) := by
  intro v w h
  funext k
  have := congrFun h k
  rw [Rs_apply, Rs_apply] at this
  exact mul_left_cancel₀ (sc_pos hT k).ne' this

lemma integral_box {T : ℝ} (hT : 0 < T) (g : (Fin (n + 1) → ℝ) → ℂ) :
    ∫ u in box n T, g u = (T : ℂ) * ∫ v in Cube (n + 1), g (Rs T v) := by
  rw [← Rs_image hT, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_Icc
    (fun x _ => (Rs T).hasFDerivAt.hasFDerivWithinAt) (Rs_injective hT).injOn g, Rs_det,
    abs_of_pos hT, ← integral_const_mul]
  simp [Complex.real_smul]

lemma integrableOn_box {T : ℝ} (hT : 0 < T) (g : (Fin (n + 1) → ℝ) → ℂ) :
    IntegrableOn g (box n T) ↔ IntegrableOn (fun v => g (Rs T v)) (Cube (n + 1)) := by
  rw [← Rs_image hT, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_Icc
    (fun x _ => (Rs T).hasFDerivAt.hasFDerivWithinAt) (Rs_injective hT).injOn g, Rs_det,
    abs_of_pos hT]
  constructor
  · intro h
    have : IntegrableOn (fun x => (T : ℂ)⁻¹ * (T • g (Rs T x))) (Cube (n + 1)) :=
      h.const_mul ((T : ℂ)⁻¹)
    refine this.congr_fun (fun v _ => ?_) measurableSet_Icc
    simp [Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne')]
  · intro h
    exact h.smul T

lemma Rs_face0 (T ε : ℝ) (y : Fin n → ℝ) : Rs T (face 0 ε y) = Fin.cons (T * ε) y := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [Rs_apply, sc, face]

/-- Inverse scaling. -/
def Rs' (T : ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun k => (sc T k)⁻¹ • ContinuousLinearMap.proj k

/-- `R` as a continuous linear equivalence. -/
def RsE {T : ℝ} (hT : 0 < T) : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (Rs T) (Rs' T)
    (fun v => by
      funext k
      change (sc T k)⁻¹ * (sc T k * v k) = v k
      rw [← mul_assoc, inv_mul_cancel₀ (sc_pos hT k).ne', one_mul])
    (fun v => by
      funext k
      change sc T k * ((sc T k)⁻¹ * v k) = v k
      rw [← mul_assoc, mul_inv_cancel₀ (sc_pos hT k).ne', one_mul])

lemma RsE_apply {T : ℝ} (hT : 0 < T) (v : Fin (n + 1) → ℝ) : RsE hT v = Rs T v := rfl

lemma fderiv_comp_Rs {T : ℝ} (hT : 0 < T) (g : (Fin (n + 1) → ℝ) → ℂ) (v : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    fderiv ℝ (fun w => g (Rs T w)) v (Pi.single k 1) =
      (sc T k : ℂ) * fderiv ℝ g (Rs T v) (Pi.single k 1) := by
  have h := (RsE hT).comp_right_fderiv (f := g) (x := v) (𝕜 := ℝ)
  change fderiv ℝ (g ∘ RsE hT) v (Pi.single k 1) = _
  rw [h, ContinuousLinearMap.comp_apply]
  change fderiv ℝ g (Rs T v) (Rs T (Pi.single k 1)) = _
  rw [Rs_single, map_smul, Complex.real_smul]

lemma prod_sc (T : ℝ) : ∏ k : Fin (n + 1), (sc T k : ℂ) = T := by
  rw [Fin.prod_univ_succ]
  simp [sc]

lemma jac_Rs {T : ℝ} (hT : 0 < T) (f : MvPolynomial (Fin n) ℂ)
    (P : (Fin (n + 1) → ℝ) → (Fin n → ℂ)) (v : Fin (n + 1) → ℝ) :
    jac f (fun w => P (Rs T w)) v = T * jac f P (Rs T v) := by
  unfold jac
  rw [← prod_sc T, ← Matrix.det_mul_row]
  congr 1
  ext i k
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Matrix.of_apply, Fin.cases_zero]
    exact fderiv_comp_Rs hT (fun w => (starRingEnd ℂ) (ev f (P w))) v k
  · simp only [Matrix.of_apply, Fin.cases_succ]
    exact fderiv_comp_Rs hT (fun w => P w j) v k

/-! ### Realification -/

/-- The complex coordinate `w ↦ w_i + i w_{N+i}`. -/
def Ec (N : ℕ) (i : Fin N) : (Fin (N + N) → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd N i)) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.natAdd N i))

lemma Ec_apply (N : ℕ) (i : Fin N) (w : Fin (N + N) → ℝ) :
    Ec N i w = (w (Fin.castAdd N i) : ℂ) + Complex.I * w (Fin.natAdd N i) := rfl

/-- Realification `ℂ^N → ℝ^{N+N}`. -/
def realify {N : ℕ} (z : Fin N → ℂ) : Fin (N + N) → ℝ :=
  Fin.append (fun i => (z i).re) (fun i => (z i).im)

lemma Ec_realify {N : ℕ} (z : Fin N → ℂ) (i : Fin N) : Ec N i (realify z) = z i := by
  rw [Ec_apply, realify, Fin.append_left, Fin.append_right, mul_comm]
  exact Complex.re_add_im (z i)

section Main

variable (f : MvPolynomial (Fin n) ℂ) (Q : (Fin (n + 1) → ℝ) → (Fin n → ℂ)) (X : ℂ → ℂ)

/-- `Z = (f ∘ Q, Q)`. -/
def Zf (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℂ := Fin.cons (ev f (Q v)) (Q v)

/-- The realified map `Φ = realify (f ∘ Q, Q)`. -/
def Φf (v : Fin (n + 1) → ℝ) : Fin ((n + 1) + (n + 1)) → ℝ := realify (Zf f Q v)

/-- Coefficient `a = X ∘ z₀`. -/
def af : (Fin ((n + 1) + (n + 1)) → ℝ) → ℂ := fun w => X (Ec (n + 1) 0 w)

/-- Covectors `dz_{j+1}`. -/
def ℓf : Fin n → ((Fin ((n + 1) + (n + 1)) → ℝ) →L[ℝ] ℂ) := fun j => Ec (n + 1) j.succ

lemma Ec_Φf (i : Fin (n + 1)) : (fun v => Ec (n + 1) i (Φf f Q v)) = fun v => Zf f Q v i :=
  funext fun v => Ec_realify _ i

variable {f Q X}

lemma differentiable_ev (f : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ => ev f z) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa [ev] using differentiable_const (c := a)
  | add p q hp hq =>
    simp only [ev, map_add] at hp hq ⊢
    exact fun z => (hp z).add (hq z)
  | mul_X p i hp =>
    simp only [ev, map_mul, MvPolynomial.eval_X] at hp ⊢
    exact fun z => (hp z).mul (differentiableAt_apply i z)

lemma clmC_apply_eq_sum (L : (Fin n → ℂ) →L[ℂ] ℂ) (h : Fin n → ℂ) :
    L h = ∑ j, h j * L (Pi.single j 1) := by
  conv_lhs => rw [show h = ∑ j, h j • Pi.single j (1 : ℂ) by ext; simp [Pi.single_apply]]
  simp [map_sum, map_smul]

lemma fderiv_ev_comp {v : Fin (n + 1) → ℝ} (hQ : DifferentiableAt ℝ Q v) (k : Fin (n + 1)) :
    fderiv ℝ (fun w => ev f (Q w)) v (Pi.single k 1) =
      ∑ j, fderiv ℂ (fun z => ev f z) (Q v) (Pi.single j 1) *
        fderiv ℝ (fun w => Q w j) v (Pi.single k 1) := by
  have h := ((differentiable_ev f (Q v)).hasFDerivAt.restrictScalars ℝ).comp v hQ.hasFDerivAt
  rw [show (fun w => ev f (Q w)) = (fun z => ev f z) ∘ Q from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [clmC_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_pi_apply' hQ, mul_comm]

lemma fderiv_conj {g : (Fin (n + 1) → ℝ) → ℂ} {v : Fin (n + 1) → ℝ} (hg : DifferentiableAt ℝ g v)
    (e : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun w => (starRingEnd ℂ) (g w)) v e = (starRingEnd ℂ) (fderiv ℝ g v e) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := g v)).comp v hg.hasFDerivAt
  rw [show (fun w => (starRingEnd ℂ) (g w)) = Complex.conjCLE.toContinuousLinearMap ∘ g from rfl,
    h.fderiv]
  rfl

lemma diff_Zf {v : Fin (n + 1) → ℝ} (hΦ : DifferentiableAt ℝ (Φf f Q) v) (i : Fin (n + 1)) :
    DifferentiableAt ℝ (fun w => Zf f Q w i) v := by
  rw [← Ec_Φf]; exact (Ec _ i).differentiableAt.comp v hΦ

lemma Ec_fderiv_Φf {v : Fin (n + 1) → ℝ} (hΦ : DifferentiableAt ℝ (Φf f Q) v) (i k : Fin (n + 1)) :
    Ec (n + 1) i (fderiv ℝ (Φf f Q) v (Pi.single k 1)) =
      fderiv ℝ (fun w => Zf f Q w i) v (Pi.single k 1) := by
  rw [← Ec_Φf, show (fun v => Ec (n + 1) i (Φf f Q v)) = Ec (n + 1) i ∘ Φf f Q from rfl,
    ((Ec _ i).hasFDerivAt.comp v hΦ.hasFDerivAt).fderiv]
  rfl

/-- Covectors realising the rows of `jac`: `conj ∘ dz₀` and `dz_{j+1}`. -/
def Lf : Fin (n + 1) → ((Fin ((n + 1) + (n + 1)) → ℝ) →L[ℝ] ℂ) :=
  Fin.cons (Complex.conjCLE.toContinuousLinearMap.comp (Ec (n + 1) 0)) (ℓf (n := n))

lemma jac_eq_covdet {v : Fin (n + 1) → ℝ} (hΦ : DifferentiableAt ℝ (Φf f Q) v) :
    jac f Q v = (Matrix.of fun k i => Lf (n := n) i (fderiv ℝ (Φf f Q) v (Pi.single k 1))).det := by
  rw [← Matrix.det_transpose]
  unfold jac
  congr 1
  ext i k
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, Fin.cases_zero]
    have h0 : DifferentiableAt ℝ (fun w => ev f (Q w)) v := by simpa [Zf] using diff_Zf hΦ 0
    rw [fderiv_conj h0]
    change _ = (starRingEnd ℂ) (Ec (n + 1) 0 _)
    rw [Ec_fderiv_Φf hΦ]
    rfl
  · rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, Fin.cases_succ]
    change _ = Ec (n + 1) j.succ _
    rw [Ec_fderiv_Φf hΦ]
    rfl

lemma det_updateRow0 {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (a : Fin m → ℂ) (B : ℂ) :
    (M.updateRow 0 (∑ j, a j • M j.succ + B • M 0)).det = B * M.det := by
  have : ∑ j, a j • M j.succ + B • M 0 = ∑ k, (Fin.cons B a : Fin (m + 1) → ℂ) k • M k := by
    rw [Fin.sum_univ_succ]
    simp [add_comm]
  rw [this, Matrix.det_updateRow_sum]
  simp

/-- **Pointwise identity**: the covector integrand is `∂̄X(f∘Q) · jac f Q`. -/
lemma tintC_eq_jac (hX : Differentiable ℝ X) {v : Fin (n + 1) → ℝ}
    (hΦ : DifferentiableAt ℝ (Φf f Q) v) :
    TintC (Φf f Q) (af X) (ℓf (n := n)) v = Problem26.dbar X (ev f (Q v)) * jac f Q v := by
  have hZ : ∀ i, DifferentiableAt ℝ (fun w => Zf f Q w i) v := fun i => by
    rw [← Ec_Φf]; exact (Ec _ i).differentiableAt.comp v hΦ
  have hQj : ∀ j, DifferentiableAt ℝ (fun w => Q w j) v := fun j => by
    simpa [Zf] using hZ j.succ
  have hQ : DifferentiableAt ℝ Q v := differentiableAt_pi.mpr hQj
  have h0 : DifferentiableAt ℝ (fun w => ev f (Q w)) v := by simpa [Zf] using hZ 0
  have hE : ∀ i k, Ec (n + 1) i (fderiv ℝ (Φf f Q) v (Pi.single k 1)) =
      fderiv ℝ (fun w => Zf f Q w i) v (Pi.single k 1) := by
    intro i k
    rw [← Ec_Φf, show (fun v => Ec (n + 1) i (Φf f Q v)) = Ec (n + 1) i ∘ Φf f Q from rfl,
      ((Ec _ i).hasFDerivAt.comp v hΦ.hasFDerivAt).fderiv]
    rfl
  have ha : ∀ w, fderiv ℝ (af X) (Φf f Q v) w = fderiv ℝ X (ev f (Q v)) (Ec (n + 1) 0 w) := by
    intro w
    have h := (hX (Ec (n + 1) 0 (Φf f Q v))).hasFDerivAt.comp (Φf f Q v) (Ec (n + 1) 0).hasFDerivAt
    rw [show af X = X ∘ Ec (n + 1) 0 from rfl, h.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [Φf, Ec_realify]
    rfl
  set JM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i k =>
    (Fin.cases (fderiv ℝ (fun w => (starRingEnd ℂ) (ev f (Q w))) v)
      (fun j => fderiv ℝ (fun w => Q w j) v) i : (Fin (n + 1) → ℝ) →L[ℝ] ℂ) (Pi.single k 1)
    with hJM
  have hjac : jac f Q v = JM.det := rfl
  set B := Problem26.dbar X (ev f (Q v))
  set A := (fderiv ℝ X (ev f (Q v)) 1 - Complex.I * fderiv ℝ X (ev f (Q v)) Complex.I) / 2
  set c : Fin n → ℂ := fun j => fderiv ℂ (fun z => ev f z) (Q v) (Pi.single j 1)
  have hT : TintC (Φf f Q) (af X) (ℓf (n := n)) v =
      (JM.updateRow 0 (∑ j, (A * c j) • JM j.succ + B • JM 0)).det := by
    rw [TintC, ← Matrix.det_transpose]
    congr 1
    ext i k
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Matrix.transpose_apply, Matrix.of_apply, Fin.cons_zero, Matrix.updateRow_self, ha, hE 0]
      have hz0 : (fun w => Zf f Q w 0) = fun w => ev f (Q w) := rfl
      rw [hz0, wirtinger, ← fderiv_conj h0, fderiv_ev_comp hQ]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hJM, Matrix.of_apply,
        Fin.cases_succ, Fin.cases_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rw [Matrix.transpose_apply, Matrix.of_apply, Fin.cons_succ,
        Matrix.updateRow_ne (Fin.succ_ne_zero j)]
      change Ec (n + 1) j.succ _ = _
      rw [hE]
      rfl
  rw [hT, hjac]
  exact det_updateRow0 JM _ B

/-- Face integrand. -/
lemma fintC_eq_face {i : Fin (n + 1)} {ε : ℝ} {y : Fin n → ℝ}
    (hd : DifferentiableAt ℝ (Φf f Q ∘ face i ε) y) :
    FintC (Φf f Q) (af X) (ℓf (n := n)) i ε y = X (ev f (Q (face i ε y))) *
      (Matrix.of fun j k => fderiv ℝ (fun y => Q (face i ε y) j) y (Pi.single k 1)).det := by
  rw [FintC, ← Matrix.det_transpose]
  congr 1
  · change X (Ec (n + 1) 0 (realify _)) = _
    rw [Ec_realify]
    rfl
  · congr 1
    ext j k
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
    change Ec (n + 1) j.succ _ = _
    have hc : (fun y => Q (face i ε y) j) = Ec (n + 1) j.succ ∘ (Φf f Q ∘ face i ε) := by
      funext y
      change _ = Ec (n + 1) j.succ (realify _)
      rw [Ec_realify]
      rfl
    rw [hc, ((Ec _ j.succ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
    rfl

end Main

end Problem26.S4

namespace Problem26.S4

open Problem26.Thimble

variable {n : ℕ}

lemma sa_ev' {f : MvPolynomial (Fin n) ℂ} (hf : QbarCoeffs f) : SA ∅ (fun z => ev f z) :=
  SA.mv_eval f SA.self fun d => SA.complex_alg (mem_algebraicClosure_iff.mp (hf d))

lemma sa_Rs (T : ℚ) : SA ∅ (Rs (n := n) (T : ℝ)) := by
  refine SA.pi_iff.mpr fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Rs_apply, sc, Fin.cons_zero]
    sadef
  · simp only [Rs_apply, sc, Fin.cons_succ, Pi.one_apply, one_mul]
    exact SA.self.app _

lemma sa_Φf {f : MvPolynomial (Fin n) ℂ} (hf : QbarCoeffs f)
    {Q : (Fin (n + 1) → ℝ) → (Fin n → ℂ)} (hQ : SA ∅ Q) : SA ∅ (Φf f Q) := by
  have hZ : ∀ i, SA ∅ (fun v => Zf f Q v i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show SA ∅ (fun v => ev f (Q v))
      exact (sa_ev' hf).comp hQ
    · show SA ∅ (fun v => Q v j)
      exact hQ.app j
  refine SA.pi_iff.mpr fun m => Fin.addCases (fun i => ?_) (fun i => ?_) m
  · simp only [Φf, realify, Fin.append_left]
    exact (hZ i).re
  · simp only [Φf, realify, Fin.append_right]
    exact (hZ i).im

lemma continuousOn_Φf (f : MvPolynomial (Fin n) ℂ) {Q : (Fin (n + 1) → ℝ) → (Fin n → ℂ)}
    (hQ : ContinuousOn Q (Cube (n + 1))) : ContinuousOn (Φf f Q) (Cube (n + 1)) := by
  have hZ : ∀ i, ContinuousOn (fun v => Zf f Q v i) (Cube (n + 1)) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show ContinuousOn (fun v => ev f (Q v)) _
      exact (MvPolynomial.continuous_eval f).comp_continuousOn hQ
    · show ContinuousOn (fun v => Q v j) _
      exact (continuous_apply j).comp_continuousOn hQ
  refine continuousOn_pi.mpr fun m => Fin.addCases (fun i => ?_) (fun i => ?_) m
  · simp only [Φf, realify, Fin.append_left]
    exact Complex.continuous_re.comp_continuousOn (hZ i)
  · simp only [Φf, realify, Fin.append_right]
    exact Complex.continuous_im.comp_continuousOn (hZ i)

lemma det_side_zero {Q : (Fin (n + 1) → ℝ) → (Fin n → ℂ)} {m : Fin n} {ε : ℝ}
    (hside : ∀ y ∈ Cube n, Q (face m.succ ε y) m = ε) {y : Fin n → ℝ} (hy : y ∈ OCube n) :
    (Matrix.of fun j k => fderiv ℝ (fun y => Q (face m.succ ε y) j) y (Pi.single k 1)).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero m fun k => ?_
  rw [Matrix.of_apply]
  have : (fun y => Q (face m.succ ε y) m) =ᶠ[𝓝 y] fun _ => (ε : ℂ) := by
    filter_upwards [(isOpen_oCube n).mem_nhds hy] with z hz using hside z (oCube_subset n hz)
  rw [this.fderiv_eq, fderiv_const_apply]
  rfl

lemma ae_oCube (d : ℕ) : ∀ᵐ y ∂(volume.restrict (Cube d)), y ∈ OCube d := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [oCube_ae_eq d] with y hy hyC
  exact (Iff.of_eq hy).mpr hyC

/-- **S4** (`Problem26.Thimble.S4Stokes`), for every `n` (paper, Proposition 11.5). -/
theorem s4Stokes (n : ℕ) : S4Stokes n := by
  intro f hf T P hT hsa hcont hside
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hT0 : ((T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT'.ne'
  set Q : (Fin (n + 1) → ℝ) → (Fin n → ℂ) := fun w => P (Rs T w) with hQdef
  have hmaps : MapsTo (Rs (n := n) T) (Cube (n + 1)) (box n T) := fun v hv => by
    rw [← Rs_image hT']; exact mem_image_of_mem _ hv
  have hQsa : SA ∅ Q := hsa.comp (sa_Rs T)
  have hQc : ContinuousOn Q (Cube (n + 1)) := hcont.comp (Rs T).continuous.continuousOn hmaps
  have hΦsa := sa_Φf hf hQsa
  have hΦc := continuousOn_Φf f hQc
  have hFT : FaceTame (Φf f Q) := goodClass_sac.faceTame ⟨hΦsa, hΦc⟩
  have hdiff := hFT.1.2.some.ae_diff
  have hJQ : IntegrableOn (jac f Q) (Cube (n + 1)) := by
    refine (integrableOn_covdet hFT.1 (Lf (n := n))).congr_fun_ae ?_
    filter_upwards [hdiff] with v hv using (jac_eq_covdet hv).symm
  have hjacRs : ∀ v, jac f P (Rs T v) = ((T : ℝ) : ℂ)⁻¹ * jac f Q v := fun v => by
    rw [hQdef, jac_Rs hT' f P v, ← mul_assoc, inv_mul_cancel₀ hT0, one_mul]
  refine ⟨(integrableOn_box hT' _).mpr ?_, fun X hX _ => ?_⟩
  · have h1 : IntegrableOn (fun v => ((T : ℝ) : ℂ)⁻¹ * jac f Q v) (Cube (n + 1)) :=
      hJQ.const_mul _
    exact h1.congr_fun (fun v _ => (hjacRs v).symm) measurableSet_Icc
  · have hXd : Differentiable ℝ X := hX.differentiable (by simp)
    have ha : ContDiff ℝ ∞ (af X) := hX.comp (Ec (n + 1) 0).contDiff
    have key := stokesSA_cov hΦsa hΦc ha (ℓf (n := n))
    rw [integral_box hT']
    have e1 : ((T : ℝ) : ℂ) * ∫ v in Cube (n + 1), dbar X (ev f (P (Rs T v))) * jac f P (Rs T v) =
        ∫ v in Cube (n + 1), TintC (Φf f Q) (af X) (ℓf (n := n)) v := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hdiff] with v hv
      rw [tintC_eq_jac hXd hv, hjacRs]
      field_simp
      exact mul_comm _ _
    change ((T : ℝ) : ℂ) * ∫ v in Cube (n + 1), _ = _
    rw [e1, key, bdry, Fin.sum_univ_succ]
    have hsideQ : ∀ m : Fin n, ∀ ε ∈ ({0, 1} : Set ℝ), ∀ y ∈ Cube n,
        Q (face m.succ ε y) m = ε := by
      intro m ε hε y hy
      have hε' : ε ∈ Icc (0 : ℝ) 1 := by rcases hε with rfl | rfl <;> simp
      have hu := hmaps (face_mem_cube (i := m.succ) hε' hy)
      have hu1 : Rs T (face m.succ ε y) m.succ = ε := by
        rw [Rs_apply]
        simp [sc, face]
      have := hside _ hu m (by rcases hε with rfl | rfl <;> simp [hu1])
      rw [hu1] at this
      exact this
    have hsideI : ∀ m : Fin n, ∀ ε ∈ ({0, 1} : Set ℝ),
        ∫ y in Cube n, FintC (Φf f Q) (af X) (ℓf (n := n)) m.succ ε y = 0 := by
      intro m ε hε
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(hFT.2 m.succ ε hε).2.some.ae_diff, ae_oCube n] with y hy hyO
      rw [fintC_eq_face hy, det_side_zero (hsideQ m ε hε) hyO, mul_zero]
      rfl
    have htime : ∀ ε ∈ ({0, 1} : Set ℝ),
        ∫ y in Cube n, FintC (Φf f Q) (af X) (ℓf (n := n)) 0 ε y =
          ∫ x in cube n, X (ev f (P (Fin.cons ((T : ℝ) * ε) x))) * faceDet P ((T : ℝ) * ε) x := by
      intro ε hε
      refine integral_congr_ae ?_
      filter_upwards [(hFT.2 0 ε hε).2.some.ae_diff] with y hy
      rw [fintC_eq_face hy]
      have hQf : ∀ y, Q (face 0 ε y) = P (Fin.cons ((T : ℝ) * ε) y) := fun y =>
        congrArg P (Rs_face0 (T : ℝ) ε y)
      simp only [hQf]
      rfl
    rw [Finset.sum_eq_zero fun m _ => by
      rw [hsideI m 1 (by simp), hsideI m 0 (by simp), sub_zero, mul_zero]]
    rw [htime 1 (by simp), htime 0 (by simp)]
    simp

end Problem26.S4
