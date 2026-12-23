module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolicRoot

/-! # Symbolic scheme points

Like terms, scheme points are known if their names are (as a graph),
plus the values of elements of the base ring. We can quantify over all
points over a given base point.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame PP

section
variable {D R A : Type} [CommRing D] [ERep D] [CommRing R] [CommRing A]
variable {δ : D →+* A}





end

/-- Symbolic context in a local ring. -/
scoped macro "SL " D:ident A:ident d:ident G:ident ", " t:term : term =>
  `(RR $D, LOCALMODEL $D $A $d $G, $t)

/-- Framed scheme, no data assumed. -/
scoped macro "SCH " R:term:max ppSpace X:ident ", " t:term : term =>
  `(ALL ($X:ident : SchFT $R) [AGFrame $X], $t)

local macro "BASE " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R], $t)





/-! ## Base points -/





/-! ## Computing naming relations -/





/-! ## Using the kernel data of a frame -/

section
variable {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]

def shares (X : SchFT R) [AGFrame X] (s : (Sp R).pt A) (a b : Vars X → A) : Prop :=
  ∃ x : X.pt s, names a x.1 ∧ names b x.1

variable {X : SchFT R} [AGFrame X] {s : (Sp R).pt A}

lemma uniqueNamed {x y : X.pt s} {a} (hx : names a x.1) (hy : names a y.1) : x = y :=
  Subtype.ext (AGFrame.unique (x.2.trans y.2.symm) hx hy)

lemma shares_iff_of_names {x : X.pt s} {a b} (h : names a x.1) :
    shares X s a b ↔ names b x.1 :=
  ⟨by rintro ⟨y,g,e⟩; exact uniqueNamed g h ▸ e,
    fun e => ⟨x,h,e⟩⟩

lemma shares_self (a : Vars X → A) :
    shares X s a a ↔ ∃ x : X.pt s, names a x.1 := by
  simp [shares]

end



/-! ## Quantification over fibers

Projection over a point-fiber is projection over tuples, guarded by the
predicate that the tuple names a point (then unique).
-/





/-! ## Action of morphisms -/





end OAI.NumberTheory.Transcendence.Effective.Symbolic
