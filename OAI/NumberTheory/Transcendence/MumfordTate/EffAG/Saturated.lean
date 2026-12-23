module

public import OAI.NumberTheory.Transcendence.Eff.MoreTools
public import OAI.NumberTheory.Transcendence.Eff.Finite
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Affine
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Finsupp.Encodable
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Countable saturation for symbolic computation

We extend `Expr` syntax slightly to allow finite lists of universally
quantified implications between coherent formulas ("sequents").

A direct ultraproduct argument, to provide the compactness/saturation for
lower approximations. In particular, if we have a cover of the saturated
models by sequents, **all** models are covered by a finite subfamily.

The two classes of models are all local rings, and algebraically closed
fields (`Cert.Model` with parameter false and true respectively).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.PP

abbrev Sequent (R ι : Type) [CommRing R] :=
  Σ n : ℕ, Expr R (ι ⊕ Fin n) × Expr R (ι ⊕ Fin n)

/-- A conjunction of sequents. -/
abbrev SeqExpr (R ι : Type) [CommRing R] :=
  List (Sequent R ι)

variable {R S ι κ : Type} [CommRing R] [CommRing S]

def sequentHolds (e : Sequent R ι) (ρ : R →+* S) (a : ι → S) : Prop :=
  ∀ b, holds e.2.1 ρ (Sum.elim a b) → holds e.2.2 ρ (Sum.elim a b)

def seqHolds (e : SeqExpr R ι) (ρ : R →+* S) (a : ι → S) : Prop :=
  ∀ f ∈ e, sequentHolds f ρ a





/-! ## Ultrafilter preliminaries -/

end OAI.NumberTheory.Transcendence.Effective.PP
end
end

noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.PP.RingUltra

open Filter

local notation "U" => Ultrafilter.toFilter (hyperfilter ℕ)

lemma prefixes {I : Type} [Countable I] (s : I → Prop) :
    ∃ l : ℕ → List I, l 0 = [] ∧ (∀ n, ∀ i ∈ l n, s i) ∧
      ∀ i, s i → ∃ n, ∀ m ≥ n, i ∈ l m := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  have fin (n) : {i | s i ∧ f i < n}.Finite :=
    ((Set.finite_Iio n).preimage hf.injOn).subset fun _ h => h.2
  refine ⟨fun n => (fin n).toFinset.toList, ?_, ?_, ?_⟩
  · simp
  · simp; exact fun _ _ h _ => h
  · intro i hi
    exact ⟨f i + 1, fun _ h => by simpa [hi]⟩

lemma avoids {I : Type} {Y : Type*} (ev : Y → I → Prop) (s : I → Prop)
    (h : ¬ ∃ l : List I, (∀ i ∈ l, s i) ∧ ∀ y, ∃ i ∈ l, ev y i)
    (l : List I) (hl : ∀ i ∈ l, s i) :
    ∃ y, ∀ i ∈ l, ¬ev y i := by
  by_contra! hn
  exact h ⟨l,hl,hn⟩



section
variable {X : ℕ → Type} [∀ n, Nonempty (X n)] {Y : Type}
    {P : ∀ n, X n → Prop} {Q : Y → Prop}
    (lim : (∀ n, X n) → Y) (surj : Function.Surjective lim)
include surj

lemma ex (h : ∀ x, Q (lim x) ↔ ∀ᶠ n in U, P n (x n)) :
    (∃ y, Q y) ↔ ∀ᶠ n in U, ∃ x, P n x := by
  classical
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := surj y
    exact ((h x).mp hy).mono (fun _ h => ⟨_,h⟩)
  · intro g
    let x (n) := if h : ∃ x, P n x then h.choose else Classical.ofNonempty
    exact ⟨lim x,(h x).mpr (g.mono fun _ e => by dsimp only [x]; rw [dite_eq_left e]; exact e.choose_spec)⟩

lemma all (h : ∀ x, Q (lim x) ↔ ∀ᶠ n in U, P n (x n)) :
    (∀ y, Q y) ↔ ∀ᶠ n in U, ∀ x, P n x := by
  rw [← not_iff_not, ← Ultrafilter.eventually_not]
  simp only [not_forall]
  exact ex lim surj (fun x => by rw [Ultrafilter.eventually_not, h])

end

/-! ## Ring ultraproduct -/

variable (A : ℕ → Type) [∀ n, CommRing (A n)]

def ideal : Ideal (∀ n, A n) where
  carrier := {x | ∀ᶠ n in U, x n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := fun hx hy => (Eventually.and hx hy).mono fun _ h => by
    rw [Pi.add_apply, h.1, h.2, add_zero]
  smul_mem' := fun _ _ h => (Eventually.mono h) fun _ g => by
    rw [smul_eq_mul, Pi.mul_apply, g, mul_zero]

abbrev Ring := (∀ n, A n) ⧸ ideal A

variable {A} {R ι κ : Type} [CommRing R]

def lim : (∀ n, A n) →+* Ring A := Ideal.Quotient.mk _

lemma lim_zero (x : ∀ n, A n) : lim x = 0 ↔ ∀ᶠ n in U, x n = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

def tuple (a : ∀ n, ι → A n) (i : ι) : Ring A := lim fun n => a n i

lemma tuple_surj : Function.Surjective (tuple (A := A) (ι := ι)) := by
  intro b
  choose x hx using fun i => Ideal.Quotient.mk_surjective (b i)
  exact ⟨fun n i => x i n, funext hx⟩

lemma elim (a : ∀ n, ι → A n) (b : ∀ n, κ → A n) :
    Sum.elim (tuple a) (tuple b) = tuple (fun n => Sum.elim (a n) (b n)) := by
  funext i
  cases i <;> rfl


variable (ρ : ∀ n, R →+* A n)

def base : R →+* Ring A := lim.comp (RingHom.pi ρ)

open MvPolynomial in
lemma los_poly (p : MvPolynomial ι R) (a : ∀ n, ι → A n) :
    eval₂ (base ρ) (tuple a) p = 0 ↔ ∀ᶠ n in U, eval₂ (ρ n) (a n) p = 0 := by
  let a' := fun i n => a n i
  change eval₂ (lim.comp _) (lim ∘ a') p = 0 ↔ _
  rw [← eval₂_comp_left, lim_zero]
  apply eventually_congr
  refine Eventually.of_forall fun n => ?_
  change Pi.evalRingHom A n (eval₂ ..) = 0 ↔ _
  rw [eval₂_comp_left]
  rfl



variable [Countable R]



end OAI.NumberTheory.Transcendence.Effective.PP.RingUltra

namespace OAI.NumberTheory.Transcendence.Effective.PP

open RingUltra



end OAI.NumberTheory.Transcendence.Effective.PP
