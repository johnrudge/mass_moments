module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Ncf
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.API
public import Mathlib.Data.Nat.Prime.Defs

/-! # Specifications: search for measuring lines and fortification

Additional API for §M.
In addition to the tasks in `Ncf`, use `diagramData` for diagrams
obtained by base change (such as `C.affine`), and `getE` for base change
arrows between them.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M


scoped macro "ENCF " J:term:max ppSpace ι:term:max ppSpace R:term:max ppSpace C:ident
    ", " t:term : term =>
  `(ALL ($C:ident : NcfLine $J $ι $R) [NcfFrame $C], ncfData $C ⟶ₑ $t)

local macro "LINE " R:ident ppSpace L:ident ", " t:term : term =>
  `(ALL ($L:ident : LineGeometry $R) [AGFrame (LineGeometry.curve $L)],
      lineGeometryData $L ⟶ₑ $t)

local macro "IDX " ι:ident ", " t:term : term =>
  `(ALL ($ι:ident : Type) [Fintype $ι] [ERep $ι], finData $ι ⟶ₑ $t)

namespace NcfEff

local macro "CTX " J:ident ppSpace ι:ident ppSpace R:ident ", " t:term : term =>
  `(ALL ($J:ident : Type) [SmallCategory $J] [ERep $J] [∀ i j : $J, ERep (i ⟶ j)]
        ($ι:ident : Type) [Fintype $ι] [ERep $ι]
        ($R:ident : Type) [CommRing $R] [ERep $R], $t)






end NcfEff


namespace NcfAPI
end NcfAPI

end OAI.NumberTheory.Transcendence.Effective
