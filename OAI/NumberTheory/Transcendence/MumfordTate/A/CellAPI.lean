module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellBasicEff
public import OAI.NumberTheory.Transcendence.Eff.Search
public import OAI.NumberTheory.Transcendence.Geo.Along.Diag

/-!
# Specifications: effective cells

`CellAPI` gives:

* Enumeration of cells and morphisms; equality of morphisms is
  semidecidable.
* Composition. The generic `CatAPI` then applies (inventory of
  isomorphisms, computing inverses).
* Constructions on cells.

Always over an enumerable noetherian ring for cells of schemes.
For small categories use finite category data.
As in finite-type algebraic geometry, presentations needn't be
canonical, arrows in formal sums can occur with repetitions, etc.

This complements the basic API, which already gives in particular:

* Working via matrix entries; computing sparse matrices (`CellEff.row`).
* Mapping a cell or a morphism by an effective functor (e.g. base change,
  or going from J to schemes via a diagram); mapping along natural
  transformations.

At the end, computations with the `Along` API.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Effective
open Cell


namespace CellAPI


section
end


end CellAPI

-- Check basic categories




/-! ## Computations along base change -/

namespace AlongEff

local macro "BASE " R:ident ppSpace S:ident ppSpace A:ident ppSpace B:ident ", " t:term : term =>
  `(ALL ($R:ident $S:ident : Type) [CommRing $R] [CommRing $S] [ERep $R]
    ($A:ident : Cell (SchFT $R)) ($B:ident : Cell (SchFT $S)) [CellRep $A] [CellRep $B], $t)


























end AlongEff

end OAI.NumberTheory.Transcendence.Effective
