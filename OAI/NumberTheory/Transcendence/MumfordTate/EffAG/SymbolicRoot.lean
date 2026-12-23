module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Terms

/-! # Entering / leaving symbolic mode

* `semi (Every R fun A _ _ ρ => ...)` via symbolic computation with
  arbitrary local ring A → `kS`. Also `EveryAC`.
* `eff_apply introEpp`: reduce production of a coherent formula (`epp`)
  to symbolic computation → `kP`. Also `introEppAC`.
* Conversely formulas and `epp` can be used during symbolic computation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open PP

section
variable (R : Type) [CommRing R]

abbrev Sentence :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A], (R →+* A) → Prop

abbrev SentenceAC :=
  ∀ ⦃A : Type⦄ [Field A] [IsAlgClosed A], (R →+* A) → Prop

def Every (p : Sentence R) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (ρ : R →+* A), p ρ

def EveryAC (p : SentenceAC R) : Prop :=
  ∀ ⦃A : Type⦄ [Field A] [IsAlgClosed A] (ρ : R →+* A), p ρ

end

scoped macro "LOCALMODEL " R:term:max ppSpace A:ident r:ident G:ident ", " t:term : term =>
  `(ALL ($A:ident : Type) [CommRing $A] [IsLocalRing $A]
        ($r:ident : $R →+* $A) ($G:ident : Ctx $r), $t)

scoped macro "ACMODEL " R:term:max ppSpace A:ident r:ident G:ident ", " t:term : term =>
  `(ALL ($A:ident : Type) [Field $A] [IsAlgClosed $A]
        ($r:ident : $R →+* $A) ($G:ident : Ctx $r), $t)

/-! ## Using compactness -/



/-! ## Validity -/



-- Use bundles with field structure to avoid transport.
private structure ACWorld (R : Type) [CommRing R] where
  A : Type
  [fld : Field A]
  [ac : IsAlgClosed A]
  ρ : R →+* A

attribute [local instance] ACWorld.fld ACWorld.ac


/-! ## Formula production -/






/-! ## Semantics -/






/-- Wrapper for predicate applications, triggering the eff rule via epp. -/
def applied {S A ι : Type} [CommRing S] [CommRing A] [IsLocalRing A]
    (p : Pred S ι) (σ : S →+* A) (a : ι → A) : Prop :=
  p σ a








/-! ## Example -/


end OAI.NumberTheory.Transcendence.Effective.Symbolic
