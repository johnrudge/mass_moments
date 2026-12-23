module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.NumberTheory.Transcendence.Groups.Representation.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConcreteDefs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import OAI.NumberTheory.Transcendence.Groups.Structure.Jordan
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.D.Claim
public import OAI.NumberTheory.Transcendence.MumfordTate.E.CommonDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Coverage
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable

/-!
# Assembly of comparison from geometric and measurement theorems
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

structure Established (geo : GeoPred) (t : Sys ⊥ Unit) : Prop
    extends RealGeo geo t where
  measuredB : M.Measures geo t B.BAppend
  measuredF : M.Measures geo t (F.Coverage pPhi)

lemma Established.measures {geo t} (h : Established geo t) :
    M.Measures geo t M.trivialAppend :=
  h.measuredF.trivial

def EstablishedInputs : Prop :=
  ∀ geo t, Established geo t → Inputs geo t pPhi ∧ F.GoodEtaleAll geo

def EstablishedComparison : Prop :=
  ∀ geo t, Established geo t → ComparisonAll geo





lemma RealGeo.fixedVector {geo t} (hr : RealGeo geo t) (hB : B.Fixed)
    (hm : M.Measures geo t B.BAppend) :
    FixedVectorAll geo :=
  hB _ _ hr.toGeoClosed hr.etTate hm hr.tateSquare (fun X => hr.deRham X)

theorem EstablishedInputs.assemblyStep (hG : RealGeoTheorem) (hB : B.Fixed)
    (hD : D.Claim) (hE : E.CommonTheorem) (hF : F.Theorem) :
    EstablishedInputs := by
  intro geo t h
  have hg := hG _ _ h.toRealGeo
  obtain ⟨he, hf⟩ := hF _ _ _ hg h.measuredF
  exact ⟨{
    toGeometry := hg
    commonEt := hE _ _ h.toGeoClosed h.measures
    kernel := (hD _ _ h.toGeoClosed h.measures).1
    fixedVector := h.toRealGeo.fixedVector hB h.measuredB
    traceAgreement := hf
  }, he⟩

theorem EstablishedComparison.assemblyStep (hi : EstablishedInputs) (hc : CoreTheorem) :
    EstablishedComparison :=
  fun _ _ h => hc _ _ _ (hi _ _ h).1






end OAI.NumberTheory.Transcendence.MumfordTate.G
