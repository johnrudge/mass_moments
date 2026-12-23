module

public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.Integer
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Groups.Affine.Units
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import Mathlib.Topology.Algebra.Group.Units
public import OAI.NumberTheory.Transcendence.Groups.Representation.Weight
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Assembly: use Deligne splitting for generation by the Hodge cocharacter
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups

lemma MHS.splittingFacts {n : Type} [DecidableEq n] [Fintype n] (M : MHS n) :
    M.SplittingFacts :=
  ⟨M.action_spec, M.iSup_piece, M.conjSub_piece_le⟩

theorem assemblyStepRatGenMHS : RatGenMHS where
  eq M := M.splittingFacts.mt_eq



end OAI.NumberTheory.Transcendence.Groups
