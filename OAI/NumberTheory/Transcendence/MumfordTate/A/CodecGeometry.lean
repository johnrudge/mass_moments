module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecFormat
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Rep
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Frames
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellFrame
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# External codes for Cells and bases

These describe the geometry inputs in purely eager terms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open AlgebraicGeometry CategoryTheory

namespace Format

section Geometry

variable {R ι : Type} [CommRing R] (cf : R → Format)

def clause (l : Label ι) (c : PP.Clause R ι) : Format :=
  .nat c.1 ∧ₙ .list (.poly (l.sum (.fin c.1)) cf) c.2

/-- Coherent formula on points with values in local rings. -/
def pp (l : Label ι) (p : PP.Pred R ι) : Format :=
  provide fun e => require (PP.Codes e p) (.list (.clause cf l) e)

variable {X Y : SchFT R} [AGFrame X] [AGFrame Y]
open AGFrame

/-- Graph on names (source then target). -/
def morphism (f : X ⟶ Y) : Format :=
  .pp cf (.sum (.fin (arity X)) (.fin (arity Y))) (graph f)

/-- Arity and kernel of the naming relation. -/
def scheme (X : SchFT R) [AGFrame X] : Format :=
  .nat (arity X) ∧ₙ .morphism cf (𝟙 X)


end Geometry

/-- As a list of (index, coefficient), repeats allowed. -/
def sparse {R ι : Type*} [AddCommMonoid R] (index : ι → Format) (cf : R → Format)
    (v : ι →₀ R) : Format :=
  provide fun xs => require (sparseSum xs = v) (.list (.pairs index cf) xs)

def free {ι : Type*} (index : ι → Format) (v : FreeAbelianGroup ι) : Format :=
  .sparse index .int (FreeAbelianGroup.toFinsupp v)

section Cell

variable {R : Type} [CommRing R] (cf : R → Format)
  {A B : Cell (SchFT R)} [∀ i, AGFrame (A.X i)] [∀ i, AGFrame (B.X i)]

/-- Row indexed by source, column by target. -/
def arrows (l : Label A.ι) (m : Label B.ι) (d : (i : A.ι) → (j : B.ι) →
    FreeAbelianGroup (A.X i ⟶ B.X j)) : Format :=
  table l fun i => table m fun j => .free (.morphism cf) (d i j)

def map (l : Label A.ι) (m : Label B.ι) (f : A ⟶ B) : Format :=
  .arrows cf l m f.f

/-- Size; scheme frames; degrees; differential. -/
def cell (l : Label A.ι) : Format :=
  .nat l.n ∧ₙ (table l fun i => .scheme cf (A.X i)) ∧ₙ
  .vec l .int A.deg ∧ₙ .arrows cf l l A.d

end Cell

/-- A semialgebraic formula. List of clauses, each clause a list of signed
integer polynomials: true for > 0, false for ≤ 0. -/
def dnf {V : Type} (l : Label V) : DNF V → Format :=
  .list (.list (.pairs (.poly l .int) .bool))

section Betti

open AGFrame Betti

variable {R : Type} [CommRing R] {s : (Sp R).pt ℂ}
  {A : Cell (SchFT R)} [∀ i, AGFrame (A.X i)] {n : ℤ}





end Betti

open Geo Opposite
variable {K : Type} [Field K] (cf : K → Format)
  {A : Cell (SchFT K)} [∀ i, AGFrame (A.X i)] {n : ℤ}


/-- Predicate on a smooth affine cocycle presentation. -/
def Roof (x : A.HD n) {B : Cell (SchFT K)} (f : B ⟶ A) (z : (B.coh (NΓ K)).E n) : Prop :=
  (∀ i, Smooth (B.X i).π) ∧
  (∀ i, IsAffine (B.X i).X) ∧
  Function.Bijective (Cell.pullD n f) ∧
  (B.coh (NΓ K)).Cycle z ∧
  Cell.pullD n f x = B.fromForms n ((B.coh (NΓ K)).cl z)



end Format

/-- Bundle a Cell with display data and degree. -/
structure Object (K : Type) [Field K] where
  cell : Cell (SchFT K)
  label : Label cell.ι
  [display : ∀ i, AGFrame (cell.X i)]
  degree : ℤ

attribute [instance] Object.display

section

variable {K : Type} [Field K] [Algebra K ℂ]

abbrev Object.Frames (A : Object K) (ι : Type) :=
  A.cell.Frames (algebraMap K ℂ) A.degree ι

def Format.object (cf : K → Format) (A : Object K) : Format :=
  .cell cf A.label ∧ₙ .int A.degree


end


structure NFObject where
  K : IntermediateField ℚ ℂ
  [nf : NumberField K]
  obj : Object K

attribute [instance] NFObject.nf


end OAI.NumberTheory.Transcendence.Effective.Codec
