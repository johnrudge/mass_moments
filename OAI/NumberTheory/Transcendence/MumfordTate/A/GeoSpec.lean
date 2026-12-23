module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import Mathlib.Data.ZMod.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Groups MumfordTate

/-- A format for data on a realization system.
By convention `nfData K` and `finData n` may be given separately. -/
abbrev SysData :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    ⦃n : Type⦄ [DecidableEq n] [Fintype n] [ERep n], Sys K n → ETask


/-- Finite index set with representation. -/
structure EFI extends FI where
  [rep : ERep α]

attribute [instance] EFI.rep

instance : CoeSort EFI Type where
  coe i := i.α

abbrev EFI.of (α : Type) [DecidableEq α] [Fintype α] [ERep α] : EFI :=
  { α }

instance : ERep EFI :=
  ⟨fun i => finData i⟩

/-- Geometric expressions: constructor tags, dimensions,
systems at leaves, Betti matrices. -/
inductive GeoExpr (K : IntermediateField ℚ ℂ) : EFI → Type 1 where
  | leaf {i : EFI} (X : Sys K i) : GeoExpr K i
  | unit : GeoExpr K (.of Unit)
  | sum {i j : EFI} (e : GeoExpr K i) (f : GeoExpr K j) : GeoExpr K (.of (i ⊕ j))
  | tens {i j : EFI} (e : GeoExpr K i) (f : GeoExpr K j) : GeoExpr K (.of (i × j))
  | dual {i} (e : GeoExpr K i) : GeoExpr K i
  | sub {i j : EFI} (e : GeoExpr K i) (b : Matrix i j ℚ) : GeoExpr K j
  | quot {i j : EFI} (e : GeoExpr K i) (b : Matrix j i ℚ) : GeoExpr K j

namespace GeoExpr

variable {K : IntermediateField ℚ ℂ} {i : EFI}

def tag : ∀ {i}, GeoExpr K i → ℕ
  | _, .leaf _ => 0
  | _, .unit => 1
  | _, .sum .. => 2
  | _, .tens .. => 3
  | _, .dual .. => 4
  | _, .sub .. => 5
  | _, .quot .. => 6


section

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  (X : Sys K n) (Y : Sys K m) (b : Matrix m n ℚ)

def Mono : Prop :=
  X.IsHom Y (b.map (algebraMap ℚ ℂ)) ∧ Function.Injective (b.map (algebraMap ℚ ℂ)).mulVec

def Epi : Prop :=
  X.IsHom Y (b.map (algebraMap ℚ ℂ)) ∧ Function.Surjective (b.map (algebraMap ℚ ℂ)).mulVec


end

/-- Is X one of the possible evaluations of an expression?
That is, can all its subexpressions be realized, obtaining X?
de Rham frames at subquotient nodes are arbitrary. -/
def Fits : ∀ {i}, GeoExpr K i → Sys K i → Prop
  | _, .leaf Y, X => X = Y
  | _, .unit, X => X = RSys.unit _ _
  | _, .sum e f, X => ∃ Y Z, e.Fits Y ∧ f.Fits Z ∧ X = Y.sum Z
  | _, .tens e f, X => ∃ Y Z, e.Fits Y ∧ f.Fits Z ∧ X = Y.tens Z
  | _, .dual e, X => ∃ Y, e.Fits Y ∧ X = Y.dual
  | _, .sub e b, X => ∃ Y, e.Fits Y ∧ Mono X Y b
  | _, .quot e b, X => ∃ Y, e.Fits Y ∧ Epi Y X b

def Valid (e : GeoExpr K i) : Prop :=
  ∃ X, e.Fits X



end GeoExpr


section

variable {n : Type} [DecidableEq n] [Fintype n] [ERep n]
  {K : IntermediateField ℚ ℂ}

/-- Compute generators for the ideal (using both matrix and inverse coordinates).
The zero locus must recover the given set exactly. -/
def glEquations (R : Type) [Field R] [Algebra R ℂ] [ERep R]
    (s : Set (GL n ℂ)) : ETask :=
  FIND ps : List (MvPolynomial (Bool × n × n) R),
    Ideal.span {p | p ∈ ps} = GLRelations R s ∧
    ∀ g, g ∈ s ↔ ∀ p ∈ ps, MvPolynomial.aeval (glEntries g) p = 0

/-- Compute generators for a vector subspace, over a given field. -/
def linSpace (R : Type) [Field R] [Algebra R ℂ] [ERep R]
    (s : Submodule ℂ (n → ℂ)) : ETask :=
  FIND l : List (n → R),
    s = Submodule.span ℂ ((fun v => (algebraMap R ℂ) ∘ v) '' {v | v ∈ l})

variable (X : Sys K n)





end


/-- Coverage of data on systems. For finite index types in arbitrary
representations we condition on supply of `finData`, i.e., listing
their elements and deciding equality. Recall anyone is free to represent
a finite set simply by numbers. -/
def SysCoverage (geo : GeoPred) (D : SysData) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n] [ERep n] (X : Sys K n),
    Can (finData n) → (Can (D K X) ↔ geo K X)


/-! ## Period input and capture -/





end OAI.NumberTheory.Transcendence.Effective
