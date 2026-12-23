module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.CommonDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.MeasureOrbitDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.MomentTheorem
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Transcendence.Groups.Group.Localization
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import OAI.NumberTheory.Transcendence.Shared.PadicSpread
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# The common group for systems, and residual motion

Given `EtOrbitTheorem`, obtain `GeometricTheorem` (qualitative §E)
and interfaces for §G and Paper 4. This includes going between arbitrary
rational and integral frames.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups Matrix

section Motion

open MvPolynomial Filter

variable {Γ n : Type} [Group Γ] [DecidableEq n] [Fintype n]
variable {ρ : Γ →* GL n ZHat}

lemma ResidualEquations.nonzero_some {b : ℕ} {p : Nat.Primes}
    (h : ResidualEquations ρ b p)
    {f : MvPolynomial (Bool × n × n) ℤ} (hf : f.totalDegree ≤ b)
    {k : Type} [Field k] [CharP k p.val] {y : GL n k}
    (hy : IsModelPoint (piGroup ρ : Set (GL n ℂ)) y) (hne : aeval (glEntries y) f ≠ 0) :
    ∃ γ, aeval (glEntries (residualRep ρ p k γ)) f ≠ 0 := by
  by_contra! hneg
  apply hne
  rw [← aeval_map_algebraMap k]
  have hs : (GLRelations ℤ (piGroup ρ : Set (GL n ℂ))).map
        (MvPolynomial.map (Int.castRingHom k)) ≤
      RingHom.ker (aeval (R := k) (glEntries y)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    exact (aeval_map_algebraMap k (glEntries y) g).trans (hy g hg)
  refine hs (h k _ (le_trans (by exact Finset.sup_mono (support_map_subset _ _)) hf) ?_)
  intro γ
  rw [← aeval_eq_eval, aeval_map_algebraMap]
  exact hneg _

lemma residualRep_ZMod (ρ : Γ →* GL n ZHat) (p : Nat.Primes) (γ : Γ) :
    residualRep ρ p (ZMod p.val) γ =
      GeneralLinearGroup.map PadicInt.toZMod (GeneralLinearGroup.map (ZHat.proj p) (ρ γ)) := by
  unfold residualRep
  rw [show ZMod.castHom _ (ZMod p.val) = RingHom.id (ZMod p.val) from Subsingleton.elim _ _]
  rfl


end Motion

variable {geo : GeoPred} {K : IntermediateField ℚ ℂ} [NumberField K]
  {n : Type} [DecidableEq n] [Fintype n]

lemma EtOrbit.tensorOrbit (h : EtOrbit geo) {X : EtSys K n} (hX : EtGeo geo K X)
    (ρ : GK K →* GL n ZHat) (hρ : ∀ p γ, X.T (p, γ) = realize ρ p γ) :
    TensorOrbit ρ := by
  intro e
  refine h.orbitIso ((etGeo_tensorClosed geo K).eval hX e) _ fun p γ => ?_
  rw [RSys.eval_T, hρ, realize_apply, ← TensorExpr.map_eval]
  rfl


/-- Interface to a system in integral coordinates. Also handles basis change. -/
lemma EtOrbit.etGroup_eq (h : EtOrbit geo) {X : Sys K n} (hX : geo K X)
    (ρ : GK K →* GL n ZHat) (b : GL n ℚ)
    (hρ : ∀ p γ, X.rho p γ =
      (MulAut.conj (GeneralLinearGroup.map (algebraMap ℚ ℂ) b)) (realize ρ p γ)) :
    Conclusion ρ ∧ ∀ p, X.etGroup p = (piGroup ρ).map
      (MulAut.conj (GeneralLinearGroup.map (algebraMap ℚ ℂ) b)).toMonoidHom := by
  let a := GeneralLinearGroup.map (algebraMap ℚ ℂ) b
  let Y := (et X).changeFrames a⁻¹ 1
  have hY : EtGeo geo K Y := by
    apply (etGeo_tensorClosed geo K).subquotient (etGeo_et hX)
    exact .of_epi (RSys.isHom_changeFrames
      (isRationalPoint_gl_iff_range.mpr ⟨b⁻¹, map_inv _ _⟩)
      (isRationalPoint_gl_iff_range.mpr ⟨1, map_one _⟩)) (mbij_gl _).2
  have hto : TensorOrbit ρ := by
    apply h.tensorOrbit hY
    intro p γ
    rw [RSys.changeFrames_T, et_T, hρ]
    simp [a, MulAut.conj_apply, mul_assoc]
  refine ⟨hto.conclusion, fun p => ?_⟩
  have he : piGroup ρ = zSubgroupClosure (Set.range (realize ρ p)) := by
    refine le_antisymm ?_ (zSubgroupClosure_minimal
      (Set.range_subset_iff.mpr (realize_mem_piGroup ρ p)) (piGroup_closed ρ))
    change (piGroup ρ : Set (GL n ℂ)) ⊆ _
    rw [← hto.zClosure_range p]
    exact zClosure_minimal (subset_zSubgroupClosure _) (zClosed_zSubgroupClosure _)
  rw [he]
  refine Eq.trans ?_ ((regular_mulAut_conj a).mulEquiv_toMonoidHom.map_zSubgroupClosure
    (Set.range (realize ρ p))).symm
  rw [RSys.etGroup, ← Set.range_comp]
  exact congrArg (fun f : GK K → GL n ℂ => zSubgroupClosure (Set.range f)) (funext (hρ p))

theorem EtOrbit.common (h : EtOrbit geo) {X : Sys K n} (hX : geo K X) :
    X.CommonEt := by
  obtain ⟨ρ, b, -, hρ⟩ := h.integralizable (etGeo_et hX)
  refine ⟨_, ?_, (h.etGroup_eq hX ρ b hρ).2⟩
  rw [Subgroup.coe_map]
  refine (piGroup_rational ρ).image fun σ hσ g => ?_
  let a := GeneralLinearGroup.map (algebraMap ℚ ℂ) b
  have ha : IsRationalPoint ℚ a := isRationalPoint_gl_iff_range.mpr ⟨b, rfl⟩
  dsimp only [a] at ha
  simp [MulAut.conj_apply, ha σ hσ]


theorem CommonTheorem.assemblyStep (h : EtOrbitTheorem) : CommonTheorem :=
  fun geo t hc hm _ _ _ _ hX => (h geo t hc hm).common hX


end OAI.NumberTheory.Transcendence.MumfordTate.E
