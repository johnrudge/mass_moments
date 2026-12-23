module

public import Problem26.Claims
public import SemialgMoments.K.Open
public import SemialgMoments.K.Defs
public import OAI.NumberTheory.Transcendence.Geo.SA.Points
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Problem26.ThmZ.Statement

/-!
# Parameters in a real closed field `k ⊆ ℝ`: base definitions

The files in `SemialgMoments/K/` are versions of the geometric and arithmetic files with
`Geo.SA kk` (semialgebraic with parameters in `kk ⊆ ℝ`) in place of `Geo.SA ∅`.

Inside these files the coefficient field is passed as an instance argument `[Coeff]`, whose only
content is a subfield `KR` of `ℝ` which is algebraically closed in `ℝ`; in this way all definitions
and theorems depend on it without explicit mention. (It is an internal device. The final statements
in `K/Main.lean` take the field `k` as an ordinary argument, and are applied with `KR := k`.)

* `KR`: the field `k`; `kk`: the same as a set. `KR` is the set of definable reals (`mem_KR`).
* `Qb = k(i)`: the field of definable complex numbers (`mem_Qb`). It is algebraically closed.

They take the place of the fields of real algebraic and of algebraic numbers.
-/

open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.K

/-- The coefficient field `k ⊆ ℝ`, algebraically closed in `ℝ`. -/
class Coeff where
  /-- the field -/
  field : IntermediateField ℚ ℝ
  closed : ∀ x : ℝ, IsAlgebraic field x → x ∈ field

variable [Coeff]

/-- The coefficient field. -/
abbrev KR : IntermediateField ℚ ℝ := Coeff.field

/-- The coefficient field as a set of parameters. -/
abbrev kk : Set ℝ := (KR : Set ℝ)

/-- The field `k(i)`. -/
abbrev Qb : IntermediateField ℚ ℂ := adjoinI KR

@[sadef const 950] theorem sa_KR {X : Type*} [Geo.SACoord X] (x : KR) :
    Geo.SA kk (fun _ : X => (x : ℝ)) := Geo.SA.of_mem x.2

theorem constR (x : KR) : Geo.SA.Const kk (x : ℝ) := sa_KR x

theorem KR_closed {x : ℝ} (h : IsAlgebraic KR x) : x ∈ KR := Coeff.closed x h

theorem mem_KR {x : ℝ} : x ∈ KR ↔ Geo.SA.Const kk x :=
  ⟨fun h => Geo.SA.of_mem h, fun h => KR_closed
    (Geo.SA.real_algebraic (k := kk) KR h fun r hr => ⟨⟨r, hr⟩, rfl⟩)⟩

theorem mem_Qb {z : ℂ} : z ∈ Qb ↔ Geo.SA.Const kk z :=
  ⟨fun h => Geo.SA.complex_mk (mem_KR.1 h.1) (mem_KR.1 h.2),
    fun h => ⟨mem_KR.2 (Geo.SA.re h), mem_KR.2 (Geo.SA.im h)⟩⟩

theorem constC (z : Qb) : Geo.SA.Const kk (z : ℂ) := mem_Qb.1 z.2

theorem Qb_of_alg {z : ℂ} (h : IsAlgebraic ℚ z) : z ∈ Qb := mem_Qb.2 (Geo.SA.complex_alg h)
theorem KR_of_alg {x : ℝ} (h : IsAlgebraic ℚ x) : x ∈ KR := mem_KR.2 (Geo.SA.real_alg h)

theorem Qbar_le : Problem26.KZ.Qbar ≤ Qb := fun _ hz => Qb_of_alg (mem_algebraicClosure_iff.mp hz)

theorem I_mem_Qb : Complex.I ∈ Qb := mem_Qb.2 Geo.SA.complex_I

theorem ofReal_mem {x : ℝ} : (x : ℂ) ∈ Qb ↔ x ∈ KR :=
  ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩

theorem conj_mem {z : ℂ} (h : z ∈ Qb) : (starRingEnd ℂ) z ∈ Qb :=
  ⟨by simpa using h.1, by simpa using neg_mem h.2⟩

/-- `Qb` contains the complex numbers algebraic over it. -/
theorem Qb_closed {z : ℂ} (h : IsAlgebraic Qb z) : z ∈ Qb :=
  mem_Qb.2 (Geo.SA.const_of_algebraic (algebraMap Qb ℂ).injective constC h)

/-- The coefficients lie in `Qb`. -/
def QbarCoeffs {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ d, AddMonoidAlgebra.coeff f d ∈ Qb

theorem sa_qbar {X : Type*} [Geo.SACoord X] {z : ℂ} (hz : z ∈ Qb) : Geo.SA kk (fun _ : X => z) :=
  Geo.SA.const (mem_Qb.1 hz)

/-- Quantifier elimination over `KR`. -/
theorem qf_univ {ι : Type*} {p : (ι → ℝ) → Prop} (hp : Geo.SA kk p) :
    Geo.SA.QF (algebraMap KR ℝ) p := hp.qf_of_mem fun x hx => ⟨⟨x, hx⟩, rfl⟩

end SemialgMoments.K

end
