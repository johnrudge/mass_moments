module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecGeometry
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SchemeAPI

/-!
# Geometry codecs: schemes, Cells, Betti and de Rham
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open CategoryTheory AlgebraicGeometry

/-! ### Geometry -/

scoped macro "ERINGFMT " R:ident ppSpace cf:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R] ($cf:ident : $R → Format),
    semiringOps $R ⟶ₑ (ALL x, codec ($cf x) (getE x)) ⟶ₑ $t)








/-! ### Cells

Coding at any given vertex numbering, if already available in the internal
representation. For canonical index representation we can bootstrap from
the size at start of cell code. -/

scoped macro "LCELL " R:ident ppSpace A:ident ppSpace l:ident ", " t:term : term =>
  `(ALL ($A:ident : Cell (SchFT $R)) [CellRep $A], INPUT $l:ident : Label ($A).ι, $t)







/-! ### Betti -/


section




end

/-! ### de Rham -/

open Geo Opposite

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

scoped macro "EFIELDFMT " K:ident ppSpace cf:ident ", " t:term : term =>
  `(ALL ($K:ident : Type) [Field $K] [ERep $K] ($cf:ident : $K → Format),
    semiringOps $K ⟶ₑ (ALL x, codec ($cf x) (getE x)) ⟶ₑ $t)


variable {K : Type} [Field K] {A : Cell (SchFT K)} [CellRep A] {n : ℤ}



omit [CellRep A] in
lemma roof_iff (x : A.HD n) (r : DRRoof A n) :
    Format.Roof x r.f r.z ↔ r.val = x := by
  let e := LinearEquiv.ofBijective _ r.bijective
  constructor
  · intro h
    exact e.symm_apply_eq.mpr h.2.2.2.2.symm
  · intro h
    exact ⟨r.smooth, r.affine, r.bijective, r.cycle, (e.symm_apply_eq.mp h).symm⟩





-- Local so as not to interfere globally with AGFrame projections.



end OAI.NumberTheory.Transcendence.Effective.Codec
