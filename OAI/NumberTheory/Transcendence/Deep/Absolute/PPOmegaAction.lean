module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmega
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPAction
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPDR

/-! Operations through the comparison to log de Rham. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local Weave LogFam

attribute [local irreducible] TraySh.U TraySh.U.map TraySh.trunc
  Coeffs.Arrow.hcell CxSh.Arrow.rg CxSh.god CxSh.Hom.rg

variable (p : ℕ) [Fact p.Prime]

abbrev Ωc : Coef (sites (snF p)) :=
  fun _ => coeffs (snF p)

abbrev Ωbc : Coef (sites (snF p)) :=
  fun L => (snBrutal p L).cdga.cx

abbrev Ωres (g : GQp p) :=
  omegaMap (permits p) (permits_sn (snBC g)) g.toRingHom (snTwist g)

abbrev aΩ : CAction snBC (Ωc p) where
  res _ g := (snTwist g).coeffArrow
  cup _ := (forms (snF p)).cup

abbrev aΩb : CAction snBC (Ωbc p) where
  res h g := ((Ωres p g).truncMap h).arrow.cxOver (snBC g)
  cup L := (snBrutal p L).cdga.cup

abbrev truncC : (Ωc p).Map (Ωbc p) :=
  fun L => ((snOmega p).toTrunc L).arrow.cdga.cx

abbrev basicC : (Sc p).Map (Ωbc p) :=
  fun L => (snBasic p L).arrow.cdga.cx

lemma truncC_maps : CMaps (aΩ p) (aΩb p) (truncC p) where
  cup L := ((snOmega p).toTrunc L).arrow.cdga.cup
  res {L K} h g := TrayCoeffs.Arrow.cx_square
    (u := (Ωres p g).arrow)
    (v := (((snOmega p).toTrunc K).reindex (snBC g)).arrow)
    (w := ((snOmega p).toTrunc L).arrow)
    (x := ((Ωres p g).truncMap h).arrow) (by
      rw [TrayCoeffs.reindex_toTrunc]
      exact (omega_trunc_sq (permits p) (permits_sn (snBC g)) g.toRingHom (snTwist g) h).symm)

lemma basicC_maps : CMaps (aS p) (aΩb p) (basicC p) where
  cup L := (snBasic p L).arrow.cdga.cup
  res {L K} h g := TrayCoeffs.Arrow.cx_square
    (v := ((snBasic p K).reindex (snBC g)).arrow) (by
      rw [snBasic_reindex]
      exact (omega_sq _ _ g.toRingHom (snTwist g) h).symm)

abbrev ΩSeries := (Ωbc p).rg
abbrev ωAct := (aΩb p).rg

abbrev snTruncate := (truncC p).rg
abbrev snBasicMap : (SSeries p).Map (ΩSeries p) := (basicC p).rg

-- `trunc_preserves`, `rg_toTrunc_cut` and `snTruncate_zero` were dropped here: they
-- are unused (superseded by `logTruncate_preserves`/`logTruncate_zero` in
-- `ComparisonProof`) and their elaboration/kernel check needed ~175 GB.

lemma basic_preserves : Preserves (sAct p) (ωAct p) (snBasicMap p) :=
  (basicC_maps p).preserves

lemma snBasic_qiso [Tray.Poincare.{0}] (L : ℕ) : (snBasicMap p L).Qiso := by
  have h : (snBasic p L).FQ :=
    (permits p).basic_fq (sn_good p) (Tray.Frame.safe_coe _ _)
  change (snBasic p L).cdga.cxHom.arrow.rg.Qiso
  rw [Coeffs.Hom.rg_arrow]
  exact fun i => (h.qiso i.unop).rg

end OAI.NumberTheory.Transcendence.Deep.Period
