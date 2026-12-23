module

public import OAI.NumberTheory.Transcendence.Geo.SA.SchemeLow
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCompute
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellFrame
public import OAI.NumberTheory.Transcendence.Geo.SA.EffAn
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellBasicEff
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB

/-! # Effective Betti cohomology of schemes

Wrappers for `eff`: `cellSAData` for a cell under the
analytic fiber functor (`EBASE`) or probe functor (`baseFamily`).
Use with `[AnSA] [BettiCompute] [CellAPI] [AG]` (or the relevant
components). See `BettiCompute` for algorithms (specs) computing
the cohomology groups, `EffAn` for semialgebraic geometry of schemes.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective
open Geo


section

variable {R T : Type} [CommRing R] [TopologicalSpace T] (e : C(T, (Sp R).pt ℂ))
    (X : SchFT R)

instance [SACoord T] : SACoord ((SFT.anProbe e).obj X) :=
  (inferInstance : SACoord (AnProbe X e))


end

namespace AnSA






variable [FreeAbAPI]






section
-- Whole-task rules as shortcuts.
attribute [local irreducible] cellSAData cellSAMap
end




end AnSA
end OAI.NumberTheory.Transcendence.Effective

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Bridge to finite format -/


namespace BettiBasisAPI


end BettiBasisAPI
end OAI.NumberTheory.Transcendence.Effective
