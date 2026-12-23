module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.GaugeSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiScheme
public import OAI.NumberTheory.Transcendence.Eff.Vector

/-! # Enumeration of simple displays of gauge vertices -/

public section
open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.Effective.DGaugeVertex

local macro "VIEW " K:ident ppSpace s:ident ", " t:term : term =>
  `(ALL ($K:ident : Type) [Field $K] [ERep $K] ($s:ident : $K →+* ℂ), $t)


section
end



end OAI.NumberTheory.Transcendence.Effective.DGaugeVertex
