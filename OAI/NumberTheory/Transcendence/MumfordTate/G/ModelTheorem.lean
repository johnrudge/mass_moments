module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Ready

/-!
# Assembly for actual systems associated with comparison models
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G
open Deep

/-- Geometric and measurement inputs on comparison models. -/
class ModelReady : Prop where
  ready (pp : PP) [pp.Model] : pp.Ready



end OAI.NumberTheory.Transcendence.MumfordTate.G
