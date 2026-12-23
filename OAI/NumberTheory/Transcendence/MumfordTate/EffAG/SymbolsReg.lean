module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsPt

/-! # Symbolic points: regular functions, opens, closed subschemes

Computations with regular functions amount to evaluation at symbolic points.
This also allows us to deal with `fullMapData`, by acting on points.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame PP

/-! ## Opens -/

private theorem atPoint_iff {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    {X : SchFT R} [AGFrame X] (p : X.X.pt A → Prop) (x : X.X.pt A) :
    (∃ a, names a x ∧ ∃ y, X.π.pt y = X.π.pt x ∧ names a y ∧ p y) ↔ p x := by
  obtain ⟨a,h⟩ := exists_name x
  exact ⟨fun ⟨_,hx,_,e,hy,hp⟩ => AGFrame.unique e hy hx ▸ hp,
    fun hp => ⟨a,h,x,rfl,h,hp⟩⟩



/-- Introduction rules use one symbolic point of X, with symbolic
computation over the base R of X. -/
scoped macro "SYMBOLICPT " R:term:max ppSpace X:term:max ppSpace
    A:ident r:ident G:ident x:ident h:ident ", " t:term : term =>
  `(LOCALMODEL $R $A $r $G,
    ALL ($x:ident : Scheme.pt (SFT.X $X) $A)
        ($h:ident : Scheme.Hom.pt (SFT.π $X) $x = Sp.pt $r),
      kPt $G $X $x ⟶ₑ $t)



/-! ## Closed -/




/-! ## Regular functions -/


-- Can often fire via local hypothesis for open membership.






/-! ## Action of arbitrary morphisms -/



/-! ## Base scheme -/







end OAI.NumberTheory.Transcendence.Effective.Symbolic

namespace OAI.NumberTheory.Transcendence.Effective

open Symbolic


end OAI.NumberTheory.Transcendence.Effective
