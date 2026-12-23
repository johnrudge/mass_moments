module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsAP
public import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-! # More tools for tests

Generic quantification over all points; ideal evaluations.
Also a tactic combinator `eff_aux` for solving side-conditions.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame

open Lean Elab Tactic in
/-- After a tactic, solve all created goals except the last with eff. -/
elab &"eff_aux " t:tactic : tactic => focus do
  evalTactic t
  let gs ← getUnsolvedGoals
  if let last :: _ := gs.reverse then
    for g in gs.dropLast do
      setGoals [g]
      evalTactic (← `(tactic| (eff; done)))
    setGoals [last]

/-- For all local points. -/
def EveryPt {R : Type} [CommRing R] (X : SchFT R)
    (p : ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A], X.X.pt A → Prop) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (x : X.X.pt A), p x



def EveryPtAC {R : Type} [CommRing R] (X : SchFT R)
    (p : ∀ ⦃A : Type⦄ [Field A] [IsAlgClosed A], X.X.pt A → Prop) : Prop :=
  ∀ ⦃A : Type⦄ [Field A] [IsAlgClosed A] (x : X.X.pt A), p x

scoped macro "ACPT " R:term:max ppSpace X:term:max ppSpace
    A:ident r:ident G:ident x:ident h:ident ", " t:term : term =>
  `(ACMODEL $R $A $r $G,
    ALL ($x:ident : Scheme.pt (SFT.X $X) $A)
        ($h:ident : Scheme.Hom.pt (SFT.π $X) $x = Sp.pt $r),
      kPt $G $X $x ⟶ₑ $t)


/-! ## On a subscheme -/

open Scheme.IdealSheafData

lemma eval_bot_iff {A : Type} [CommRing A] {X : Scheme.{0}} (I : X.IdealSheafData) (x : X.pt A) :
    I.eval x = ⊥ ↔ x ∈ Set.range I.subschemeι.pt :=
  eval_eq_bot_iff_exists ..








end OAI.NumberTheory.Transcendence.Effective.Symbolic

namespace OAI.NumberTheory.Transcendence.Effective



end OAI.NumberTheory.Transcendence.Effective
