module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCochain
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellFrame
public import OAI.NumberTheory.Transcendence.Eff.Finsupp

/-! # Effective singular chains

Pairings, operations, cycle tests in effective frames of chains, notably
singular chains on semialgebraic spaces and the corresponding cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.BettiEff
open CategoryTheory Opposite Betti

scoped macro "BFrame " Fs:ident+ ", " t:term : term =>
  Fs.foldrM (init := t) fun F t =>
    `(ALL ($F:ident : Frame) [∀ i, ERep (Frame.gen $F i)], $t)


local macro "BEval " F:term:max ppSpace A:term:max ", " t:term : term =>
  `(ALL [∀ i, ERep (Cx.E (Frame.cochain $F $A) i)],
      (INPUT i, getE (@Frame.eval $F $A _ i)) ⟶ₑ $t)

@[effect] lemma liftAddHom :
    Can (ALL (ι : Type*) [ERep ι] (A : Type*) [AddCommMonoid A] [ERep A]
      (B : Type*) [AddCommMonoid B] [ERep B],
      addOps B ⟶ₑ getE (Finsupp.liftAddHom :
        (ι → A →+ B) ≃+ ((ι →₀ A) →+ B))) := by
  eff_intro' ι A B +_
  eff_split
  · eff_intro f
    eff_apply Vector.sparse_lift
    · eff
    · simp only [Finsupp.liftAddHom_apply_single]
      eff
  · eff_intro g i a
    eff_change getE (g (Finsupp.single i a))
    eff

@[effect] lemma adj :
    Can (BFrame F, BCoef A B, BEval F (A →+ B),
      addOps B ⟶ₑ INPUT i, getE (F.adj (i := i) (A := A) (B := B))) := by
  unfold Frame.adj
  eff

@[effect] lemma coeff :
    Can (BFrame F, BCoef A B, ALL i, INPUT g : A →+ B,
      getE (F.coeff (i := i) g)) := by
  unfold Frame.coeff
  eff

@[effect] lemma univ :
    Can (BFrame F, BCoef A, INPUT i, BEval F (A →+ F.gen i →₀ A),
      getE (F.universal A i)) := by
  unfold Frame.universal
  eff


@[effect] lemma boundary :
    Can (BFrame F, BCoef A, INPUT i j, ALL h : i + 1 = j,
      BEval F (A →+ F.gen i →₀ A), cxOps (F.cochain (A →+ F.gen i →₀ A)) ⟶ₑ
      getE (F.boundary (A := A) h)) := by
  unfold Frame.boundary
  eff

@[effect] lemma push :
    Can (BFrame F G, ALL f : F ⟶ G, BCoef A, INPUT i,
      BEval F (A →+ G.gen i →₀ A), BEval G (A →+ G.gen i →₀ A),
      getE (f.pull (A →+ G.gen i →₀ A)) ⟶ₑ getE (f.push (A := A) (i := i))) := by
  unfold Frame.Hom.push
  eff











@[effect] lemma pair :
    Can (BFrame F, BCoef A B C, BEval F A,
      addOps C ⟶ₑ INPUT (p : A →+ B →+ C) (i : ℤ), getE (F.pair (i := i) p)) := by
  eff_intro' F A B C p i x
  eff_apply Vector.sparse_lift
  · eff
  · simp only [Frame.pair_single]
    eff

@[effect] lemma isCycle :
    Can (BFrame F, BCoef A, INPUT i, getE (F.boundary (A := A) (sub_add_cancel i 1)) ⟶ₑ
      decEqE (F.gen (i - 1) →₀ A) ⟶ₑ INPUT c : F.gen i →₀ A, getE (F.IsCycle c)) := by
  unfold Frame.IsCycle
  eff







@[effect] lemma hom_smul :
    Can (ALL (R : Type*) [Semiring R] [ERep R] (A : Type*) [AddCommMonoid A] [ERep A]
      [Module R A], smulOps R A ⟶ₑ getE (AddMonoidHom.smul : R →+ A →+ A)) := by
  eff_intro' R A +h
  eff_apply h

@[effect] lemma hom_flip :
    Can (ALL (A : Type*) (B : Type*) (C : Type*)
      [AddZeroClass A] [AddZeroClass B] [AddCommMonoid C] [ERep A] [ERep B] [ERep C],
      INPUT p : A →+ B →+ C, getE p.flip) := by
  eff_intro' A B C (p,h) y x
  eff_apply h x y <;> eff


@[effect] lemma hom_mul :
    Can (ALL (R : Type*) [NonUnitalNonAssocSemiring R] [ERep R],
      getE (fun x y : R => x * y) ⟶ₑ getE (AddMonoidHom.mul : R →+ R →+ R)) := by
  eff_intro' R +h
  eff_apply h

/-! ## Simplicial chains -/


open Simplicial

scoped instance (priority := low) repSimplex (K : SSet.{0}) (n : ℕ) [ERep (SS.Gen K n)] :
    ERep (K _⦋n⦌) :=
  (inferInstance : ERep (SS.Gen K n))

@[effect] lemma ss_gen :
    Can (BSS K, ALL n i h, getE (SS.gen (K := K) (i := i) n h)) := by
  eff_intro' K n i h
  subst i
  eff_split <;> eff_intro (x,h) <;> eff_apply h







@[effect low] lemma ss_simplex_dec :
    Can (BSS K, ALL n, decEqE (SS.Gen K (n : ℕ)) ⟶ₑ decEqE (K _⦋n⦌)) := by
  eff_intro' K n +h
  eff_apply h

@[effect low] lemma ss_simplex_enum :
    Can (BSS K, ALL n, enumerate (SS.Gen K (n : ℕ)) ⟶ₑ enumerate (K _⦋n⦌)) := by
  eff_intro' K n +h
  eff_apply h

/-- Regard a singular simplex as a continuous map. -/
def simplexEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    sing X _⦋n⦌ ≃ C(simplex n,X) := .refl _









/-! ## Cell generators -/

section
variable {C : Type*} [Category* C] (X : Cell C) (K : C ⥤ SSet.{0}) (n : ℤ)

def cellEquiv : SS.CellGen X K n ≃
    { t : (Σ i, Σ q, K.obj (X.X i) _⦋q⦌) // X.deg t.1 + t.2.1 = n } where
  toFun g := ⟨⟨g.i,g.q,g.s⟩,g.h⟩
  invFun z := ⟨z.val.1,z.val.2.1,z.property,z.val.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance repCellGen [ERep X.ι] [∀ i k, ERep (SS.Gen (K.obj (X.X i)) k)] :
    ERep (SS.CellGen X K n) :=
  ⟨fun g => getE g.i ∧ₑ getE g.q ∧ₑ getE g.s⟩
end

local macro "BCGen " C:ident ppSpace X:ident ppSpace K:ident ", " t:term : term =>
  `(ALL ($C:ident : Type*) [Category* $C] ($X:ident : Cell $C) ($K:ident : $C ⥤ SSet.{0})
    [ERep (Cell.ι $X)] [∀ i k, ERep (SS.Gen (Functor.obj $K (Cell.X $X i)) k)], $t)

@[effect] lemma gen_mk :
    Can (BCGen C X K, ALL n, INPUT i q, ALL h, INPUT s,
      getE (⟨i,q,h,s⟩ : SS.CellGen X K n)) := by
  eff_intro' C X K n i q h s
  eff_change getE i ∧ₑ getE q ∧ₑ getE s
  eff


@[effect] lemma gen_proj :
    Can (BCGen C X K, ALL n, INPUT g : SS.CellGen X K n,
      getE g.i ∧ₑ getE g.q ∧ₑ getE g.s) := by
  eff_intro' C X K n (g,h)
  eff_apply h

@[effect] lemma cellEquiv_eff :
    Can (BCGen C X K, ALL n, getE (cellEquiv X K n)) := by
  eff_intro' C X K n
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma gen_dec :
    Can (BCGen C X K, decEqE X.ι ⟶ₑ
      (INPUT i q, decEqE (K.obj (X.X i) _⦋q⦌)) ⟶ₑ
      ALL n, decEqE (SS.CellGen X K n)) := by
  eff_intro' C X K n x y
  rw [← (cellEquiv X K n).injective.eq_iff]
  eff

@[effect] lemma gen_enum :
    Can (BCGen C X K, enumerate X.ι ⟶ₑ getE X.deg ⟶ₑ
      (INPUT i q, enumerate (K.obj (X.X i) _⦋q⦌)) ⟶ₑ
      INPUT n, enumerate (SS.CellGen X K n)) := by
  eff_intro' C X K n
  eff_apply can_enum_surj _ _ (cellEquiv X K n).symm (Equiv.surjective _) <;> eff

@[effect] lemma cellMk :
    Can (BCGen C X K, getE X.deg ⟶ₑ BCoef A, getE (SS.cellMk (R := A) X K)) := by
  unfold SS.cellMk
  eff









/-- Regard a singular simplex as a continuous map. -/
def singSimplex {C : Type*} [Category* C] (F : C ⥤ TopCat.{0}) (Y : C) (q : ℕ) :
    (singDiagram F).obj Y _⦋q⦌ ≃ C(simplex q, F.obj Y) := .refl _


@[effect] lemma cellNat_map :
    Can (BCGen C X K, ALL (L : C ⥤ SSet.{0})
      [∀ i k, ERep (SS.Gen (L.obj (X.X i)) k)] (f : K ⟶ L),
      (INPUT i q,
        getE (fun s : K.obj (X.X i) _⦋q⦌ => (f.app (X.X i)).app _ s)) ⟶ₑ
      ALL n, getE (SS.CellGen.map (A := X) (n := n) f)) := by
  unfold SS.CellGen.map
  eff

@[effect 1100] lemma cellNat_push :
    Can (BCGen C X K, ALL (L : C ⥤ SSet.{0})
      [∀ i k, ERep (SS.Gen (L.obj (X.X i)) k)] (f : K ⟶ L) (n : ℤ),
      getE (SS.CellGen.map (A := X) (n := n) f) ⟶ₑ BCoef A,
        getE ((SS.cellNat X f).push (A := A) (i := n))) := by
  eff_intro' C X K L f n A c
  rw [SS.cellNat_push]
  eff


@[effect low] lemma ss_gen_map :
    Can (BSS K L, ALL f : K ⟶ L,
      (INPUT q, getE (fun s : K _⦋q⦌ => f.app _ s)) ⟶ₑ
      INPUT i, getE (SS.Gen.map (i := i) f)) := by
  eff_intro' K L f +h i
  eff_destruct! i with [q] [q]
  · eff_apply h q
    eff
  · eff_intro s
    eff_abort
    exact isEmptyElim s









/-! ### Examples -/




end OAI.NumberTheory.Transcendence.Effective.BettiEff
