module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactConn
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Pre
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Describes

/-!
# Direct sums, splits
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH
open Groups

variable {B : L.Base} {m n k I : Type} {d : I → Type}

namespace Strand

variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  [Fintype k]






end Strand


variable [DecidableEq m] [Fintype I] [∀ i, Fintype (d i)]



variable [DecidableEq I] [∀ i, DecidableEq (d i)]

namespace Journey









omit [Fintype I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] in
lemma diag_conn (q : ℚ[X]) (M : ∀ i, Matrix (d i) (d i) ℚ[X]) (z) :
    blockDiagonal' (fun i => conn q (M i) z) = conn q (blockDiagonal' M) z := by
  rw [conn, blockDiagonal'_map _ _ (map_zero _), ← blockDiagonal'_smul]
  rfl



end Journey
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
