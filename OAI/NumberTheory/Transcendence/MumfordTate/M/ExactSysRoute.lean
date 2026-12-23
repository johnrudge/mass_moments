module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBasic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import OAI.NumberTheory.Transcendence.Groups.RSys.Weights
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
public import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPure
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFarmReady
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactRepresents
import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Measurement via weight-sharp affine reduction
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open AlgebraicGeometry Cell Deep Groups

local notation "s" => algebraMap ℚ ℂ

variable [RealizationKit] (pp : PP) [SysFacts pp]
  {n : Type} [DecidableEq n] [Fintype n]
  {A : SchFT ℚ} {i a : ℤ}

private lemma reads (r : (single A).Frames s i n) (a : ℤ) :
    RSys.Reads ((sysRule pp ⊥).reader s)
      (((single A).gsys s i r.b).tateTwist (GSys.tate s) a)
      ((r.sys pp ⊥).tateTwist tateSys a) :=
  (r.reads_sys pp bot_le .rat).tateTwist (reads_tateSys_bot pp .rat) a


variable [Resolution] [Geo.Mixed]


variable [Betti.StiffGeometry]
   (farm : FarmMeasurement)

include farm



variable {pp} {X : Sys ⊥ n} {N : ℤ}



end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
