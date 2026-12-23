module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Pre
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block

/-!
# Represented system of a strong setup
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Setup

open Groups Deep Matrix

local notation "s" => algebraMap ℚ ℂ
variable {S : Setup} {pp : PP}




variable [Cell.Frames.Existence]

lemma Strong.reads_anchor (nat : (sysRule pp ⊥).Natural)
    {r : (S.atPt S.a).Frames s S.r S.indices} (hb : r.b = S.b) :
    RSys.Reads ((sysRule pp ⊥).reader s) S.universal (r.sys pp ⊥) := by
  rw [universal, ← hb]
  exact nat.reads .rat r



end OAI.NumberTheory.Transcendence.MumfordTate.M.Setup
