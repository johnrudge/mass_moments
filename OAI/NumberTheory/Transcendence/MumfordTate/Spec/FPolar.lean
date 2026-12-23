module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.Analysis.Normed.Module.Connected
public import OAI.NumberTheory.Transcendence.Geo.Spread.Models
public import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
public import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Geo.Betti.IntegralGL
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPure
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open AlgebraicGeometry Cell Curves Betti CategoryTheory Module Matrix Groups

local notation "Ipt" => Sp.pt (RingHom.id ℂ)

variable {r : ℕ}

open PSpace Function

/-! ## The projective class extends over probes -/

namespace Study


variable {ι : Type} [Finite ι]



lemma continuous_lift : Continuous (relPtLift Ipt (ι := ι)) := by
  apply Continuous.subtype_mk
  apply (rel_pb ι _).isEmbedding_pt.continuous_iff.mpr
  apply Continuous.prodMk
  · simp; exact continuous_const
  · simp; exact continuous_id

variable (w : cohom ℚ ((rel ι _).pt Ipt) 2)


section Sample

variable {T : Type} [TopologicalSpace T]


variable (t : T)






variable [StiffGeometry] [CompactSpace T] [T2Space T]



end Sample

/-! ## The form computed in different fibers -/

variable [StiffGeometry]


variable [ArchTateTheory]

local notation "hodge" => hodgeGauge (RingHom.id ℂ)
local notation "tate" => GSys.tate (RingHom.id ℂ)




namespace Datum
variable (i : ℤ)



variable {i} {n : Type} [DecidableEq n] [Fintype n]






omit [StiffGeometry] in
lemma line_eq (i : ℤ) : View.line i = ((tate).linePow (-i)).restrict ⊤ hodge := by
  apply RSys.ext
  · rw [RSys.restrict_P, RSys.linePow_P, GSys.tate, GSys.lefschetz, RSys.dual_P,
      gsys_P, map_one, _root_.one_zpow]; rfl
  · funext t
    change gl1.symm _ = ((tate).T (hodge t)) ^ (-i)
    apply gl1.injective
    rw [gl1.apply_symm_apply, map_zpow, gauge_tateAction t, _root_.zpow_neg,
      _root_.inv_zpow, inv_inv]

variable [HodgePolar] [Geo.Mixed]


end Datum


end Study
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
