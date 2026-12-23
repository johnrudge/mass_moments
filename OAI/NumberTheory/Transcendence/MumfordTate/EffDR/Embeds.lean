module

public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import OAI.NumberTheory.Transcendence.Eff.AlgDefs
public import OAI.NumberTheory.Transcendence.Eff.MoreData
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-!
# Fields with an effective embedding

For tasks that can use a complex embedding but whose specification
doesn't depend on that choice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective


/-- Enumerable field equipped with an effective embedding at
algebraic values; `eff_intro K _ _ _ _`. -/
scoped macro "EDRFIELD " Ks:ident+ ", " t:term : term => do
  Ks.foldrM (init := t) fun K t =>
    `(ALL ($K:ident : Type) [Field $K] [ERep $K],
       enumField $K ⟶ₑ embedsEff $K ⟶ₑ $t)



end OAI.NumberTheory.Transcendence.Effective
