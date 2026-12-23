module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import Mathlib.AlgebraicGeometry.FunctionField
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.Transcendence.Geo.Point.AChart
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.AlgebraicGeometry.Group.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Number-field models

We prove `NFTheory` by spreading out; the endomorphism ring in the
abelian-variety case is finite over `ℤ` by complex uniformization so
we only have to spread out finitely many extra morphisms. We do not
have to spread out finiteness properties because goodness and
abelian-variety-ness reflect along extension of the ground field.
-/

public section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence


namespace Spread

structure ComplexNF where
  field : IntermediateField ℚ ℂ
  nf : NumberField field

namespace ComplexNF

attribute [instance] nf

instance : Preorder ComplexNF := Preorder.lift field

instance : Nonempty ComplexNF := ⟨⟨⊥, by constructor⟩⟩

instance : IsDirectedOrder ComplexNF where
  directed i j := by
    refine ⟨⟨i.field ⊔ j.field, ?_⟩, ?_, ?_⟩
    · constructor
    · exact le_sup_left (a := i.field) (b := j.field)
    · exact le_sup_right (a := i.field) (b := j.field)

@[expose, implicit_reducible]
def ringTower : RingTower (WithTop ComplexNF) :=
  (RingTower.intermediateFieldsStages field (fun _ _ h => h)).withTop
    (A := CommRingCat.of qbar)
    (fun i => CommRingCat.ofHom (inclQbar i.field).toRingHom)
    (fun _ _ _ => by ext; rfl)

instance : ringTower.Good := by
  apply RingTower.good_withTop
  · intro (x : qbar)
    let K := IntermediateField.adjoin ℚ ({x.val} : Set ℂ)
    have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional x.property
    exact ⟨⟨K, by constructor⟩, (⟨_, IntermediateField.subset_adjoin ℚ _
      (Set.mem_singleton _)⟩ : K), rfl⟩
  · intro i a b e
    obtain rfl : a = b := inclQbar_injective i.field e
    exact ⟨_, le_rfl, rfl⟩

abbrev tower : Tower (WithTop ComplexNF) := ringTower.spec

end ComplexNF
end Spread

namespace AGp

open Spread

section Marks

variable {k k' : Type} [Field k] [Field k'] {G : AGp (Sp k)} {G' : AGp (Sp k')}
    {u : Sp k' ⟶ Sp k}



end Marks

private lemma fp (G : AGp (Sp qbar)) : IsFP G.alg.π := by
  have : LocallyOfFinitePresentation G.alg.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  constructor

open ComplexNF

variable [BasicFacts.{0}]




end AGp
end OAI.NumberTheory.Transcendence
