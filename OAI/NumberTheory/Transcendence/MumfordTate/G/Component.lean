module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Groups.Representation.Defs
import OAI.NumberTheory.Transcendence.MumfordTate.G.Torsor
import OAI.NumberTheory.Transcendence.MumfordTate.G.Arithmetic
import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTopology
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Tangent.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Field
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
import OAI.NumberTheory.Transcendence.Arith.Relative

/-!
# Component field

The kernel fixing components corresponds exactly to the algebraic part
of the period field. Also the remaining parts of `ComponentComparison`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys K n}

lemma Etale.exists_kernel [NumberField K] (h : X.Etale) (ℓ : Nat.Primes) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), K ≤ L ∧
      ∀ σ : GK K,
        X.rho ℓ σ ∈ zIdentityComponent X.group ↔ σ.val ∈ GK L := by
  let H := (zIdentityComponent X.group).comap (h.rhoHom ℓ)
  obtain ⟨s, hs, he⟩ :=
    zInducing_subtype_val.zOpen_iff.mp (zOpen_zIdentityComponent X.group)
  have e : X.rho ℓ ⁻¹' s = H := by
    ext σ
    exact Set.ext_iff.mp he ⟨_, X.rho_mem_group ℓ σ⟩
  have ho : IsOpen (H : Set (GK K)) := by
    let := zariski (GL n ℂ)
    exact e ▸ IsOpen.preimage (h.continuous_rho ℓ) hs
  obtain ⟨L, hL, hKL, eq⟩ := exists_GKrel_eq H ho
  exact ⟨L, hL, hKL, fun σ => Set.ext_iff.mp (congrArg SetLike.coe eq.symm) σ⟩

namespace Comparison

variable (h : X.Comparison)
include h

lemma jump_mem_mt_iff (ℓ) {σ : GalC} (hσ : Fixes σ K) :
    X.jump σ ∈ X.mt RI.hod ↔ X.rho ℓ hσ.resGK ∈ X.mt RI.hod := by
  rw [h.mt_eq, ← (zIdentityComponent _).mul_mem_cancel_right
    (h.jump_component ℓ hσ), mul_inv_cancel_left]

variable [NumberField K]







end Comparison

namespace Comparison

variable (h : X.Comparison)
include h





lemma monodromy_closure (ℓ) : zClosure (Set.range (X.rho ℓ)) = SetLike.coe X.group := by
  rw [← h.etale.coe_etGroup, h.etGroup_eq]



variable [NumberField K]




end Comparison
end OAI.NumberTheory.Transcendence.Groups.RSys
