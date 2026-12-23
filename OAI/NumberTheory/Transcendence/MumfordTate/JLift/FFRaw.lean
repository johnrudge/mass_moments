module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFModel
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
public import OAI.NumberTheory.Transcendence.Arith.Local.Ax

/-!
# Raw algebra: invert p and Teichmüller of pi

Before normed completions we use this single localization and its operations.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O
local notation "K" => unram p
local notation "W" => integers K






namespace Raw




variable {Y : Type*} [CommRing Y]









/-! ### Unramified scalars -/





/-! ### Frobenius -/






/-! ### Galois -/






end Raw

/-! ### Monomials -/

variable (p) in
def pc (k : ℤ) : ℚ_[p] := (p : ℚ_[p]) ^ k

variable (p) in
lemma pc_val (k) : pc p k = (p : ℚ_[p]) ^ k := by rfl



@[simp] lemma pc_zero : pc p 0 = 1 := zpow_zero _

lemma pc_neg (k) : pc p (-k) = (pc p k)⁻¹ := zpow_neg ..

lemma norm_pc (k) : ‖pc p k‖ = (p : ℝ)⁻¹ ^ k := by rw [pc_val,norm_zpow,norm_p]

lemma pc_nat (n : ℕ) : pc p n = (p : ℚ_[p]) ^ n := zpow_natCast ..

lemma pc_alg (Y : Type*) [Field Y] [Algebra ℚ_[p] Y] (k) :
    algebraMap ℚ_[p] Y (pc p k) = (p : Y) ^ k := by rw [pc_val,map_zpow₀,map_natCast]

namespace Raw













end Raw
end OAI.NumberTheory.Transcendence.FF.Construction
