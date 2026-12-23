module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
public import OAI.NumberTheory.Transcendence.Geo.Proj.Equations
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.NumberTheory.Transcendence.Geo.QC.PSpace
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.Geo.Proj.Separates
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
import OAI.NumberTheory.Transcendence.Geo.Ideal.Smooth
import OAI.NumberTheory.Transcendence.Geo.Proj.General
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Reaching a good complete intersection by regular cuts

* `Checkpoint f` is a factorization of X=scheme(f) → projective space.
* `Checkpoint.Remaining S`: the checkpoint has the right dimension
  and X is defined in it by equations still on the list (set S).
* Over an infinite field, this condition continues to hold after a
  suitable regular cut, removing a maximal-degree index from S.
* Start with projective space and the full list; when the list is empty
  the checkpoint is isomorphic to X.
* Finally use the cuts-induction to deduce line-bundle cohomology
  for positive-dimensional good complete intersections. This is
  `CICohom`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function Filter

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

section Test

variable {X : Scheme.{0}} [IsLocallyNoetherian X]

variable {α : Type} {l : Filter α}

private theorem regular_affine {U : X.Opens} (hU : IsAffineOpen U)
    (s : α → Γ(X,U))
    (h : ∀ x hx, ∀ᶠ a in l, IsRegular (X.germOs U x hx (s a))) :
    ∀ᶠ a in l, ∀ x hx, IsRegular (X.germOs U x hx (s a)) := by
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have : ∀ᶠ a in l, ∀ p ∈ associatedPrimes Γ(X,U) Γ(X,U), s a ∉ p := by
    apply (associatedPrimes.finite ..).eventually_all.mpr
    intro p hp
    obtain ⟨hp,t,rfl⟩ := isAssociatedPrime_iff.mp hp
    obtain ⟨x,hx,e⟩ : ∃ x hx, X.germOs U x hx t ≠ 0 := by
      by_contra! bad
      apply hp.ne_top
      rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
      exact X.germOs_ext (fun x hx => by rw [bad, map_zero])
    filter_upwards [h x hx] with a ha hm
    have : s a * t = 0 := Submodule.mem_colon_singleton.mp hm
    exact e (ha.left (by dsimp only; rw [← map_mul, this, map_zero, mul_zero]))
  filter_upwards [this] with a ha x hx
  have hs : s a ∈ nonZeroDivisors Γ(X,U) := by
    by_contra hn
    change s a ∈ (nonZeroDivisors Γ(X,U) : Set _)ᶜ at hn
    rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors, Set.mem_iUnion₂] at hn
    exact hn.elim fun p ⟨hp,e⟩ => ha p hp e
  let := (X.germOs U x hx).toAlgebra
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  have : IsLocalization p.primeCompl (X.Os x) := hU.isLocalization_stalk ⟨x,hx⟩
  rw [isRegular_iff_mem_nonZeroDivisors]
  exact IsLocalization.nonZeroDivisors_le_comap p.primeCompl (X.Os x) hs

private theorem eventually_regular [CompactSpace X] (L : X.Line) (s : α → X.Raw)
    (hs : ∀ a, L.Reg (s a))
    (h : ∀ x, ∀ᶠ a in l, IsRegular (s a x)) :
    ∀ᶠ a in l, ∀ x, IsRegular (s a x) := by
  suffices ∀ᶠ a in l, ∀ x ∈ (Set.univ : Set X), IsRegular (s a x) by simpa
  refine isCompact_univ.induction_on (p := fun t => ∀ᶠ a in l, ∀ x ∈ t, IsRegular (s a x))
    (by simp) (fun _ _ e h => h.mono fun _ h x hx => h x (e hx))
    (fun _ _ e h => (e.and h).mono fun _ hh x hx => Or.elim hx (hh.1 x) (hh.2 x)) ?_
  intro x _
  obtain ⟨u,hu⟩ := L.exists_frame' x
  obtain ⟨_,⟨U,hU,rfl⟩,hx,e⟩ := X.isBasis_affineOpens.mem_nhds_iff.mp hu.eventually
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hx), ?_⟩
  let frame : X.𝒪.Rawˣ := u
  have hfr : L.RegOn U frame.val := fun _ h => e h
  choose t ht using fun a => (hfr.frame_iff'.mp (fun _ _ => hs a _)).exists_section
  have eqv (a x hx) : IsRegular (X.germOs U x hx (t a)) ↔ IsRegular (s a x) := by
    rw [ht, Pi.mul_apply, isRegular_mul_iff]
    exact and_iff_right ((u⁻¹).isUnit.map (Pi.evalRingHom _ x)).isRegular
  exact (regular_affine hU t (fun x hx => (h x).mono fun a => (eqv a x hx).mpr)).mono
    fun a ha x hx => (eqv a x hx).mp (ha x hx)

end Test

variable {K : Type} [Field K]




namespace Checkpoint













variable {C}


section Perturb

-- Remove i from insert i S, cutting by f_i plus combinations
-- of other remaining equations.



variable (f i)



variable {f i}


private theorem range_option {α β : Type} (b : β) (t : α → β) :
    (insert b (Set.range t)) = Set.range (fun a : Option α => a.elim b t) := by
  ext
  simp [Option.exists, eq_comm]




end Perturb










/-! ## Cohomology through successive cuts -/

variable (C)




variable {C}

private theorem over_lemma {Y Z : Scheme.{0}} {j : Z ⟶ Y}
    {a : Y ⟶ Sp K} {b : Z ⟶ Sp K} (h : j ≫ a = b) :
    j.map𝒪.LiesOver (RingHom.id _) a.spSections b.spSections := by
  subst b
  apply RingHom.ext
  intro k
  ext z
  exact congrFun (j.comp_spCoord a k).symm z




end Checkpoint


end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI


end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
