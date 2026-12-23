module

public import OAI.NumberTheory.Transcendence.Arith.Local.Adic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Topology.Algebra.MvPolynomial
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorSearch
public import OAI.NumberTheory.Transcendence.Geo.Spread.Models
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEtLisse
public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc

/-!
# Effective unramifiedness threshold

By spread and search we can find good models of proper anchors.
This gives an effective threshold at which all prime-to-p
Galois actions are unramified. Using joint extraction, we
also get such thresholds for general systems from period data.
-/

@[expose] public noncomputable section

open Matrix AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Anchor

open Deep Groups MumfordTate Spread Arith.Local

/-! ## Models -/

def GoodModel (X : Cell (SchFT ℚ)) (n : ℕ) : Prop :=
  ∃ M : SCell (AwayFactorial n),
    (∀ j, Smooth (M.obj.X j).π ∧ IsProjective (M.obj.X j).π) ∧
    Nonempty (X ≅ M.obj.bch (Sp.map (awayToRat n)))




lemma integral {p : Nat.Primes} {n : ℕ} (h : n.factorial < p.val)
    (φ : ℚ →+* Qpbar p) (x : AwayFactorial n) :
    ‖φ (awayToRat n x)‖ ≤ 1 := by
  have hu : IsUnit (algebraMap ℤ ℤ_[p] (n.factorial : ℤ)) := by
    rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos n) h)
  let f := IsLocalization.Away.lift (n.factorial : ℤ)
    (S := AwayFactorial n) hu
  have : φ.comp (awayToRat n) = ((algebraMap ℚ_[p] (Qpbar p)).comp
      (algebraMap ℤ_[p] ℚ_[p])).comp f :=
    IsLocalization.ringHom_ext (Submonoid.powers (n.factorial : ℤ)) (Subsingleton.elim ..)
  rw [← RingHom.comp_apply, this, RingHom.comp_apply, RingHom.comp_apply, norm_algebraMap']
  exact (f x).property

variable [EtCellPBC.{0}] [SmoothGeneric] [ArtinKit]


variable {K : IntermediateField ℚ ℂ}


variable {m : Type} [DecidableEq m] [Fintype m]


open scoped PeriodScope


end OAI.NumberTheory.Transcendence.Effective.Anchor
