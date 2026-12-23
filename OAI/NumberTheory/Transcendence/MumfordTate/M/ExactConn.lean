module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHODE
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# Connections: some basic formulas
-/

@[expose] public section
noncomputable section

open Polynomial Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Curves M.RH

variable (B : L.Base)

namespace L.Base

/-- Denominator after removing the factor `X`. -/
def tailPoly : ℚ[X] :=
  B.shape.choose.map (algebraMap ℤ ℚ)

lemma d_eq_tail : B.line.d = X * B.tailPoly :=
  B.shape.choose_spec.2

lemma tailPoly_zero : B.tailPoly.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, tailPoly, coeff_map, B.shape.choose_spec.1, map_one]

lemma tailPoly_sep : B.tailPoly.Separable :=
  B.sep.of_dvd (by rw [B.d_eq_tail]; exact dvd_mul_left ..)

lemma t_unit : IsUnit B.line.t := by
  have h := B.line.d_unit
  rw [B.d_eq_tail, map_mul] at h
  exact isUnit_of_mul_isUnit_left h

end L.Base

namespace M.RH

variable {B}

lemma evQ_X (z) : evQ z X = z := eval₂_X ..

lemma evQ_zero (p : ℚ[X]) : evQ 0 p = algebraMap ℚ ℂ (p.eval 0) := by
  rw [evQ_eq, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero]

lemma Route.ev_X (r : Route B) : r.ev X = r.z := evQ_X _

lemma Route.evR_t (r : Route B) : r.evR B.line.t = r.z :=
  (r.evR_poly _).trans r.ev_X

lemma Route.z_ne (r : Route B) : r.z ≠ 0 := B.ne_zero _

lemma Route.tail_ne (r : Route B) : r.ev B.tailPoly ≠ 0 := by
  have h : r.ev B.line.d ≠ 0 := r.d_ne
  rw [B.d_eq_tail, map_mul] at h
  exact right_ne_zero_of_mul h

end M.RH

namespace M.Trellis

variable {n : Type} {B}





end M.Trellis
end OAI.NumberTheory.Transcendence.MumfordTate
