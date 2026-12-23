module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Shape
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-!
# The P6 seed

Counterpart of `sec:i8`. The carrier containing many clocks from A to C is the
*scalar register*. Here we use **dual clocks**: polynomials in the ordinary
monomial basis on the input side; a "shift" translates them. On top of
this translation one may apply small divided derivatives and monomial
multiplications. The translation steps depend on a family of variables
indexed by `Pace.Vars`, the same variables in every stage of descent.

`scalar` is a four-site polynomial tensor carrying this register with
the choice of operation at B. `Bundle.tensor` is an auxiliary tensor
**without** variables. One such bundle is available for each step of
descent; think of it as a dormant package, containing slow clocks on
a simplex and some free labels/wires.

Crucially these are raw resources: they do not specify a final external
format or local restrictions. Actual tensor terms can then be built by
taking their products, tensoring passive wires (or other already-bounded
tensors), and restricting by local maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed


/-! ## Indices -/

/-- Simplex of slow-clock monomial indices. -/
@[ext] structure Simplex (d : Type) [Fintype d] (n : ℕ) where
  val : d → ℕ
  bound : ∑ j, val j ≤ n

namespace Simplex

variable {d : Type} [Fintype d] {n : ℕ}

theorem le (x : Simplex d n) (j) : x.val j ≤ n := by
  apply le_trans _ x.bound
  exact Finset.single_le_sum (f := x.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

instance : Nonempty (Simplex d n) :=
  ⟨⟨(fun _ => 0), by simp⟩⟩

instance : Fintype (Simplex d n) := by
  classical
  let f (x : Simplex d n) (j : d) : Fin (n+1) := ⟨x.val j, Nat.lt_succ_of_le (x.le j)⟩
  exact Fintype.ofInjective f fun x y h =>
    Simplex.ext (funext fun j => congrArg Fin.val (congrFun h j))

theorem card (d : Type) [Fintype d] (n : ℕ) :
    Fintype.card (Simplex d n) = (n + Fintype.card d).choose (Fintype.card d) := by
  classical
  let e : Simplex d n ≃ {f : Option d → ℕ // ∑ j, f j = n} := {
    toFun x := ⟨fun s => Option.elim s (n - ∑ j, x.val j) x.val, by
      simpa [Fintype.sum_option] using (Nat.sub_add_cancel x.bound)⟩
    invFun y := ⟨(fun j => y.val (some j)), by
      have := y.2
      rw [Fintype.sum_option] at this
      omega⟩
    left_inv x := rfl
    right_inv y := by
      apply Subtype.ext
      funext j
      cases j with
      | none =>
        change n - ∑ j, y.val (some j) = y.val none
        have := y.2
        rw [Fintype.sum_option] at this
        omega
      | some _ => rfl
  }
  rw [Fintype.card_congr (e.trans (Sym.equivNatSumOfFintype _ _).symm),
    Sym.card_sym_eq_choose, Fintype.card_option,
    show Fintype.card d + 1 + n - 1 = n + Fintype.card d by omega]
  exact Nat.choose_symm_add

end Simplex

/-- Orders (divided derivative, multiplication), constrained in
differential order and in amount of degree increase. -/
@[ext] structure Orders (growth extra : ℕ) where
  deriv : ℕ
  mul : ℕ
  deriv_le : deriv ≤ growth
  mul_le : mul ≤ deriv + extra

namespace Orders
variable {g e : ℕ}

instance : Nonempty (Orders g e) :=
  ⟨⟨0, 0, Nat.zero_le _, Nat.zero_le _⟩⟩

def bound : Orders g e ↪ Fin (g+1) × Fin (g+e+1) where
  toFun t :=
    (⟨t.deriv, Nat.lt_succ_of_le t.deriv_le⟩,
     ⟨t.mul, Nat.lt_succ_of_le (t.mul_le.trans (Nat.add_le_add_right t.deriv_le e))⟩)
  inj' _ _ h :=
    Orders.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)

instance : Fintype (Orders g e) := by
  classical
  exact Fintype.ofInjective _ Orders.bound.injective

end Orders

/-! ## Scalar register -/

def pascal {R : Type} [CommSemiring R] (x : R) (k i : ℕ) : R :=
  (i.choose k : R) * x ^ (i-k)

/-- Coefficient of u^k in u^b ∂^[a] (u+x)^i. -/
def op {R : Type} [CommSemiring R] (x : R) (a b k i : ℕ) : R :=
  if b ≤ k then
    ((k-b+a).choose a : R) * pascal x (k-b+a) i
  else 0

variable {L : ℕ}













theorem map_op {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : R) (a b k i : ℕ) :
    f (op x a b k i) = op (f x) a b k i := by
  simp [op, pascal, apply_ite f]


/-! ## Slow clock and bundles -/






/-- Bundle metadata (two free label types). -/
structure Bundle where
  A : Type
  W : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [neA : Nonempty A]
  [neW : Nonempty W]

namespace Bundle
attribute [instance] finA finW neA neW


variable (b : Bundle) (d : Type) [Fintype d]






end Bundle
end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
