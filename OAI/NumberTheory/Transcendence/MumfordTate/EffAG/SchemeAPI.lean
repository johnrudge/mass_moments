module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.CategoryAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Affine
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import OAI.NumberTheory.Transcendence.Eff.RingHom

/-! # Specifications: effective schemes

The core interface for search over schemes. Inputs always include
appropriate enumerable-ring data (`ERING`) and scheme data (`ESCH`).

* `SchAPI` gives enumeration of displayed schemes and Hom-sets;
  composition, semideciding equality, products, base change, etc.
* For isomorphisms use the generic `CatAPI`.
* Interactions with `Sp`.
* Efficiency here only means computability (no complexity bounds!).

Further geometry/effectiveness interfaces are in later modules.

## Base change

Between a scheme over R and one over S there are often morphisms
*f* lying over a known map on bases *u*. We can use `mapData X Y f`
for data of *f*. It's the same format as `getE` for a morphism of
`SchFT` (same base). If *a* is cartesian, `getE a` for `a : Cart u X Y`.

These don't include data for *u*: that's a separate input
`getE u` (`u : Sp R ⟶ Sp S`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Spectra -/

local macro "RS " Rs:ident+ ", " t:term : term => do
  Rs.foldrM (init := t) fun R t =>
    `(ALL ($R:ident : Type) [CommRing $R] [ERep $R], $t)

namespace SpecEff









end SpecEff

/-! ## Unfolding rules -/

namespace SchEff

open AGFrame SFT















end SchEff

/-! ## Search, products, base change -/

open SFT


namespace SchAPI


end SchAPI

namespace SchEff








-- Best when applied explicitly to a pair of schemes.

end SchEff

end OAI.NumberTheory.Transcendence.Effective
