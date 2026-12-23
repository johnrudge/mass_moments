module

public import OAI.NumberTheory.Transcendence.Geo.SA.FrameOps
public import OAI.NumberTheory.Transcendence.Eff.FP
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import OAI.NumberTheory.Transcendence.Geo.Cx.TermBC
public import OAI.NumberTheory.Transcendence.Geo.SA.Topology
public import OAI.NumberTheory.Transcendence.Geo.Betti.Admission
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-! # Effective perfection by dévissage

Suppose we have a cell, and a realization in simplicial sets.
We show: given effective presentation and perfection at each term,
plus effective action of the differential, we also have effective
perfection for the cell. We use the short exact sequence of peeling
off a top term.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open CategoryTheory Opposite Betti Frame
open scoped BettiEff

variable {C : Type*} [Category* C] (X : Cell C) (K : C ⥤ SSet.{0})

abbrev TermReps := ∀ i n, ERep (SS.Gen (K.obj (X.X i)) n)



scoped macro "KCell " C:ident ppSpace K:ident ppSpace X:ident ", " t:term : term =>
  `(ALL ($C:ident : Type*) [Category* $C] ($K:ident : $C ⥤ SSet.{0})
    ($X:ident : Cell $C) [ERep (Cell.ι $X)] [TermReps $X $K],
    termData $X $K ⟶ₑ $t)

lemma cell_bound :
    Can (ALL (C : Type*) [Category* C] (X : Cell C) (K : C ⥤ SSet.{0}) [ERep X.ι],
      finData X.ι ⟶ₑ getE X.deg ⟶ₑ frBound (SS.cellFrame X K)) := by
  eff_intro' C X K +_ +_
  eff_obtain b hb : FIND b : ℤ, ∀ i, b ≤ X.deg i
  · eff_search
    · obtain ⟨b,hb⟩ := (Set.finite_range X.deg).bddBelow
      exact ⟨b,fun i => hb ⟨i,rfl⟩⟩
    · eff
    · eff
  eff_use b
  · eff
  · intro n g
    exact (hb g.i).trans (by have := g.h; omega)


section
variable [Subsingleton X.ι] (i : X.ι)

def toTerm (P : Cᵒᵖ ⥤ Cx) : X.coh P ⟶ₖ (P.obj (op (X.X i))).shift (-X.deg i) where
  f n := X.ev P n i (n + -X.deg i)
  comm {m n} h x := by
    have hd : ∀ j, X.d i j = 0 := by
      intro j
      apply X.d_deg
      rw [Subsingleton.elim i j]
      omega
    change Cx.sign (-X.deg i) • (P.obj _).d (by omega) (x.val i _) =
      ((X.coh P).d h x).val i (n + -X.deg i)
    rw [Cell.val_d' h x i (show m + -X.deg i + 1 = n + -X.deg i by omega)]
    simp [hd]

def oneMap : shift (SS.frame (K.obj (X.X i))) (-X.deg i) ⟶ SS.cellFrame X K where
  pull A _ := toTerm X i (SS.via K A)
  naturality _ := rfl

lemma weak_oneMap : Weak (oneMap X K i) := by
  intro A _
  apply Cx.Hom.qiso_of_bijective
  intro n
  let : Unique X.ι := ⟨⟨i⟩, fun _ => Subsingleton.elim ..⟩
  exact ((X.cohEEquiv (SS.via K A) n).toEquiv.trans (Equiv.piUnique _)).bijective

end



local macro "Cut " X:term:max ppSpace c:ident ", " t:term : term =>
  `(ALL $c:ident : Cell.Cut $X, getE (Cell.Cut.keep $c) ⟶ₑ $t)

variable {X} (cut : X.Cut)
local instance [ERep X.ι] : ERep cut.low.ι := (inferInstance : ERep cut.Lo)
local instance [ERep X.ι] : ERep cut.high.ι := (inferInstance : ERep cut.Hi)
local instance [h : TermReps X K] : TermReps cut.low K := fun i n => h i.val n
local instance [h : TermReps X K] : TermReps cut.high K := fun i n => h i.val n








end OAI.NumberTheory.Transcendence.Effective.FramePerf
