module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Groups.Representation.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.D.Kernel
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Groups.Tangent.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Field
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
import OAI.NumberTheory.Transcendence.Groups.RSys.Torsor
import OAI.NumberTheory.Transcendence.Fields.Core

/-!
# Genericity and torsors

* Criterion for genericity from D and arithmetic comparison.
* Dimension and the torsor over qbar.
* `TorsorComparison` results.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate Matrix

variable {K : IntermediateField ℚ ℂ}
variable {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}

lemma mul_rho_mem_zClosureOver_of_kernel (h : ∀ e, (X.eval e).KernelLemma) (ℓ σ) :
    X.P * X.rho ℓ σ ∈ zClosureOver K {X.P} := by
  apply (zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries).mpr
  intro p hp
  obtain ⟨e, u, he⟩ := exists_coeff_polys.{0,0} n p.totalDegree
  obtain ⟨v, hv⟩ := he K p le_rfl
  rw [hv, map_mul, Units.val_mul, ← mulVec_mulVec]
  refine h e _ _ ?_ ?_ ?_ ℓ σ
  · intro τ hτ
    exact funext fun i => hτ (v i)
  · intro τ _
    exact funext fun i => map_intCast τ (u i)
  · exact (hv ℂ X.P).symm.trans (hp _ rfl)

lemma ArithmeticComparison.generic_of_kernel (hc : X.ArithmeticComparison)
    (h : ∀ e, (X.eval e).KernelLemma) : X.Generic := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [generic_iff_forall, ← hc.etGroup_eq ℓ]
  exact hc.etale.etGroup_subset
    (zClosed_zClosureOver.preimage (regular_const.mul regular_id))
    (mul_rho_mem_zClosureOver_of_kernel h ℓ)



variable [NumberField K]


namespace Comparison

variable (h : X.Comparison)
include h

set_option backward.isDefEq.respectTransparency false in
lemma jump_mem_mt {σ : GalC} (hσ : Fixes σ qbar) : X.jump σ ∈ X.mt RI.hod := by
  have hk : Fixes σ K := fun x => hσ ⟨_, nf_le_qbar K x.prop⟩
  have hr : hk.resGK = 1 := by
    ext x
    exact (galCRes_coe σ x).trans (hσ x)
  have hj := h.jump_component ⟨2, Nat.prime_two⟩ hk
  rwa [hr, h.etale.map_one, mul_one, Subgroup.inv_mem_iff, ← h.mt_eq] at hj

lemma group_restrict_qbar : (X.restrict qbar RI.hod).group = X.mt RI.hod := by
  let H := X.restrict qbar RI.hod
  refine le_antisymm ?_ (H.mt_le_group id)
  exact H.group_le (X.zClosed_mt _) (X.definedOver_mt _)
    (X.T_mem_mt _) (fun _ => h.jump_mem_mt)


end Comparison


namespace Comparison
variable (h : X.Comparison)
include h





end Comparison

section
attribute [local instance high] zariski

lemma connectedComponentIn_torsor
    {k : IntermediateField ℚ ℂ} {I : Type*} (Y : RSys k I n) :
    connectedComponentIn Y.torsor Y.P =
      {q | Y.P⁻¹ * q ∈ zIdentityComponent Y.group} := by
  ext q
  rw [Set.mem_ofPred, ← SetLike.mem_coe, coe_zIdentityComponent]
  have eq : (Y.P⁻¹ * ·) '' Y.torsor = SetLike.coe Y.group := by
    rw [Y.torsor_eq_image, Set.image_image]
    simp
  have hc (a : GL n ℂ) : Continuous (a * ·) :=
    (regular_const.mul regular_id).continuous
  constructor
  · intro hq
    simpa only [eq, inv_mul_cancel] using
      (hc Y.P⁻¹).continuousOn.mapsTo_connectedComponentIn Y.P_mem_torsor hq
  · intro hq
    simpa only [← Y.torsor_eq_image, mul_one, mul_inv_cancel_left] using
      (hc Y.P).continuousOn.mapsTo_connectedComponentIn (s := SetLike.coe Y.group) Y.group.one_mem hq

end


end OAI.NumberTheory.Transcendence.Groups.RSys
