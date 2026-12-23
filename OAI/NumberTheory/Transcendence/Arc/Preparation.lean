module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Nilpotent.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import OAI.NumberTheory.Transcendence.MatrixApprox.Route
public import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
public import OAI.NumberTheory.Transcendence.Curves.Continuation.System
public import Mathlib.Topology.Subpath
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget

/-!
# Preparing an arc

Intermediate packet. Before invoking the analytic continuation theorem,
we do geometry and arithmetic once for each number of sheets. We prepare
this much data:

* slot alphabet and endpoint gauges (power series), over qbar;
* over ℂ, for the embeddings of interest, a terrain: a finite cover of the
  punctured plane at the level of path actions, with local system, and
  displaying charts in slot coordinates; tags across a fiber on each end;
* match gauges with chart Taylor series and (tag-to-tag) transports with
  simultaneous updates.

Everything is subject to bounds, but the gears of approximation (jet
lengths, localization parameters, tests by possibly large-degree representations)
can wait until **after** this step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (log exp)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ}

/-- A path local system in a wreath product, given with gauges, and
moderate growth. `C` a constant, `H` an intercept for the gauges only. -/
structure Terrain (ι : Type) [DecidableEq ι] [Fintype ι]
    (S : Type) [Fintype S] (A : Finset ℂ) where
  F : U A → Type
  [fin : ∀ x, Fintype (F x)]
  chart (x) : Coord S (F x) ℂ
  act {x y : U A} : πpath x y → F x ≃ F y
  tr {x y : U A} : πpath x y → F x → GL ι ℂ

attribute [instance] Terrain.fin

namespace Terrain

variable {S : Type} [Fintype S] {A : Finset ℂ} (T : Terrain ι S A)

def localMat (x) (u : T.F x) (z : ℂ) : GL ι ℂ :=
  T.tr (direct x (toU _ z)) u

def localWrite (x) (u : T.F x) (s : S) (z : ℂ) : ℂ :=
  (T.chart (toU _ z)).mat s (T.act (direct x (toU _ z)) u)

def localRead (x) (u : T.F x) (s : S) (z : ℂ) : ℂ :=
  (T.chart (toU _ z)).inv (T.act (direct x (toU _ z)) u) s


variable [NeZero n] {x y : U A}


end Terrain



namespace Slot
variable [NeZero n]



end Slot


end OAI.NumberTheory.Transcendence.Arc
