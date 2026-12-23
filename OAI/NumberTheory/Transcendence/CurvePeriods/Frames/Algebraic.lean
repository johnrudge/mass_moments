module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Local
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
public import OAI.NumberTheory.Transcendence.Shared.Compound
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.NumberTheory.NumberField.CMField

/-!
# Relaxing the rational-basis condition to a ground-number-field condition

Betti convergence combined with geometry yields convergence for a
larger class of systems. Basis changes can be taken over the coefficient
field instead of over ℚ (with a compatibility requirement at finite
places built into `IsRepeated` here).

Proof by restriction of scalars. The rational enlarged system has each
desired system as a filtered retract. As in One/Companions/Blocks
(on subfields of ℂ) we use the trace-dual splitting to see this.

We also show (`exists_encodings`) how arbitrary test matrices with
entries in comparison fields propagate from *polynomials* with ground
field coefficients in a single comparison system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open Matrix Module Arith
open scoped Kronecker

/-- A local Betti framing. Here coefficients are in the ground field. -/
structure Framing (K n : Type) [Field K] [Fintype n] [DecidableEq n] where
  r : Matrix n n K
  unit : IsUnit r
  wt : n → ℝ

namespace Framing

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
  (F : Framing K n)

section
variable {L : Type} [Field L] [Algebra K L]
  (T : Matrix n n L)

/-- Chart; T is the transposed local comparison. -/
def matrix : Matrix n n L := F.r.map (algebraMap K L) * T

@[implicit_reducible]
def tests : Tests K L (n → K) :=
  .ofMatrix K (F.matrix T) F.wt

lemma tests_apply (j : n) (x : n → K) :
    (F.tests T).row j x = (F.matrix T *ᵥ fun j => algebraMap K L (x j)) j :=
  Tests.ofMatrix_apply ..

lemma matrix_unit (h : IsUnit T) : IsUnit (F.matrix T) :=
  (F.unit.map (algebraMap K L).mapMatrix).mul h

lemma spans (h : IsUnit T) : (F.tests T).Spans :=
  Tests.ofMatrix_spans K (linearIndependent_rows_of_isUnit (F.matrix_unit T h)) _

lemma unit_from_ext {R : Matrix n n K} (h : IsUnit (R.map (algebraMap K L))) :
    IsUnit R := by
  simpa only [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, isUnit_map_iff] using h


end

variable {m : Type} [Fintype m] [DecidableEq m]

variable (m) in
def copies : Framing K (n × m) where
  r := F.r ⊗ₖ (1 : Matrix m m K)
  unit := Matrix.IsUnit.kronecker F.unit isUnit_one
  wt j := F.wt j.1

def IsRepeated (G : Framing K (n × m)) : Prop :=
  ∃ H : Framing K n, G = H.copies m

variable [NumberField K] (i : RootI K)




end Framing
end OAI.NumberTheory.Transcendence.CurvePeriods.Frames
end
end

/-! ## Restriction of scalars to ℚ -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Framing
open Matrix Module Arith
open scoped Kronecker

variable {K n m : Type} [Field K] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]


variable [NumberField K] {l : Type} [Fintype l] [DecidableEq l]
  (b : Basis l ℚ K)




variable (n) in
def lift : Matrix (n × l) n K :=
  of fun i j => if i.1 = j then b i.2 else 0

variable (n) in
def proj : Matrix n (n × l) K :=
  (lift n b.traceDual)ᵀ




section Local

variable {L : Type} [Field L] [CharZero L] [Algebra K L]
  (F : Framing K n) (T : Matrix n n L)

omit [CharZero L] in
lemma kron_lift :
    (T ⊗ₖ (1 : Matrix l l L)) * (lift n b).map (algebraMap K L) =
      (lift n b).map (algebraMap K L) * T := by
  ext ⟨i,k⟩ j
  simp only [lift, mul_apply, of_apply, map_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, one_apply, apply_ite (algebraMap K L), map_zero,
    mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_comm]

omit [CharZero L] in
lemma proj_kron :
    T * (proj n b).map (algebraMap K L) =
      (proj n b).map (algebraMap K L) * (T ⊗ₖ (1 : Matrix l l L)) := by
  apply transpose_injective
  rw [transpose_mul, transpose_mul, ← transpose_map, proj, transpose_transpose,
    ← kroneckerMap_transpose, transpose_one, kron_lift]



end Local

section Commute

variable (T : Matrix m m ℂ)

local notation "C" => ((1 : Matrix n n ℂ) ⊗ₖ T ⊗ₖ (1 : Matrix l l ℂ))



end Commute

variable (i : RootI K)



end OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Framing

/-! ## Encoding arbitrary tests by polynomials over K -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open Matrix Module Arith MvPolynomial

variable {K d σ : Type} [Field K]
  [Fintype d] [DecidableEq d]
  [Fintype σ] [DecidableEq σ]

section
variable {L : Type} [Field L] [Algebra K L]

/-- Polynomial encoding, with evaluation recovering a system of local
tests up to one scalar. T is a transposed comparison. -/
structure Encoding (x : σ → K) (T : Matrix σ σ L)
    (B : Matrix d d L) (w : d → ℝ) where
  unit : IsUnit T
  unitB : IsUnit B
  m : ℝ
  low (i) : m ≤ w i
  P : d → d → MvPolynomial σ K
  δ : ℕ
  deg (i j) : (P i j).totalDegree ≤ δ
  s : L
  ne : s ≠ 0
  eval (i j) : aeval (T *ᵥ (algebraMap K L ∘ x)) (P i j) = s * B i j

/-- Special case for finite places. -/
def Encoding.Plain {x : σ → K} {T : Matrix σ σ L} {B : Matrix d d L} {w}
    (e : Encoding x T B w) : Prop :=
  T = 1 ∧ e.δ = 0 ∧
    ∃ R : Matrix d d K, R.map (algebraMap K L) = B ∧ ∀ i j, e.P i j = C (R i j)

open IntermediateField

omit [Fintype σ] [DecidableEq σ] in
open scoped algebraAdjoinAdjoin in
lemma clear_encoding {ι : Type} [Finite ι] (z : σ → L) (v : ι → L)
    (h : ∀ i, v i ∈ adjoin K (Set.range z)) :
    ∃ s : L, s ≠ 0 ∧ ∀ i, ∃ p : MvPolynomial σ K, aeval z p = s * v i := by
  let R := Algebra.adjoin K (Set.range z)
  let E := adjoin K (Set.range z)
  obtain ⟨⟨b, hb⟩, vb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun i => (⟨v i, h i⟩ : E))
  refine ⟨b.val, fun h0 => nonZeroDivisors.ne_zero hb (Subtype.ext h0), ?_⟩
  intro i
  obtain ⟨g,hg⟩ := vb i
  have mem : b.val * v i ∈ Algebra.adjoin K (Set.range z) := by
    have eq : g.val = b.val * v i := congrArg Subtype.val hg
    rw [← eq]
    exact g.property
  rwa [Algebra.adjoin_range_eq_range_aeval] at mem

variable {T : Matrix σ σ L} {B : Matrix d d L}

lemma encode (x : σ → K) (t : IsUnit T) (b : IsUnit B) (w : d → ℝ)
    (h : ∀ i j, B i j ∈ adjoin K (Set.range (T *ᵥ (algebraMap K L ∘ x)))) :
    Nonempty (Encoding x T B w) := by
  obtain ⟨m, hm⟩ := Finite.exists_ge w
  obtain ⟨s, ns, h⟩ := clear_encoding _ (fun z : d × d => B z.1 z.2) (fun _ => h _ _)
  choose P eq using h
  obtain ⟨δ, deg⟩ := Finite.exists_le (fun k => (P k).totalDegree)
  exact ⟨t, b, m, hm, fun i j => P (i, j), δ, fun i j => deg (i,j), s, ns, fun i j => eq (i,j)⟩

lemma encode_plain (x : σ → K) (t : T = 1) (b : IsUnit B) (w : d → ℝ)
    (h : ∀ i j, B i j ∈ (⊥ : IntermediateField K L)) :
    ∃ e : Encoding x T B w, e.Plain := by
  obtain ⟨m, hm⟩ := Finite.exists_ge w
  choose r hr using fun i j => mem_bot.mp (h i j)
  subst T
  exact ⟨⟨isUnit_one, b, m, hm, fun i j => C (r i j), 0, by simp,
    1, one_ne_zero, by simp [hr]⟩, rfl, rfl, of r, Matrix.ext hr, fun _ _ => rfl⟩

end

variable [NumberField K]



variable {i : RootI K}

namespace Center


open IntermediateField Filter









end Center

open Filter


end OAI.NumberTheory.Transcendence.CurvePeriods.Frames
