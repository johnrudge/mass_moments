module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Weave
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTrunc

/-! Period coefficients and their operations for the p-adic comparison. -/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep

open Arith.Local AlgebraicGeometry

lemma ATower.BiHom.rat_eq_tensorPair {p : ℕ} [Fact p.Prime] {A B C : ATower p}
    (f : A.BiHom B C) :
    f.rat = tensorPair ℚ_[p] f.lim := by
  ext
  simp

namespace PP

variable {p : ℕ} [Fact p.Prime]
  {X Y : Cell (SchFT (Qpbar p))} {i j k : ℤ}

lemma crossET_eq (h : i+j=k) :
    Cell.crossET p h (A := X) (B := Y) =
      tensorPair ℚ_[p] (Cell.crossETZ p h) :=
  ATower.BiHom.rat_eq_tensorPair _

lemma pay_cross {L : ℕ∞} (h : i+j=k)
    (x : PC p L ⊗[ℤ_[p]] X.ETZ p i) (y : PC p L ⊗[ℤ_[p]] Y.ETZ p j) :
    pay L (tensorPair _ (Cell.crossETZ p h) x y) =
      tensorPair _ (Cell.crossET p h) (pay L x) (pay L y) := by
  rw [crossET_eq]
  exact tensorUp_tensorPair ..

def pushPC {L K N M : ℕ∞} (h : K ≤ L) (e : M ≤ N) (g : GQp p) :
    PC p L N →ₐ[ℤ_[p]] PC p K M :=
  (PD.lowerAlg h e).comp (PD.mapAlg p L N (onInt g))

end PP
namespace Weave

open PP

abbrev periodsZ (p : ℕ) [Fact p.Prime] : Fam p :=
  fun L X i => AddCommGrpCat.of (PC p L ⊗[ℤ_[p]] X.ETZ p i)

abbrev periods (p : ℕ) [Fact p.Prime] : Fam p :=
  fun L X i => AddCommGrpCat.of (TC p L ⊗[ℚ_[p]] X.ET p i)

variable (p : ℕ) [Fact p.Prime]

abbrev periodsZOps : Ops (periodsZ p) where
  res h g f := (tensorCoeff (pushPC h (by rfl) g)).toAddMonoidHom.comp
    ((f.pullETZ p _).baseChange _).toAddMonoidHom
  shift {_ X} _ _ _ h :=
    ((X.shiftETZX (SFT.forget _) p h).toLinearMap.baseChange _).toAddMonoidHom
  cross h := Et.toBiAdd (tensorPair _ (Cell.crossETZ p h))

abbrev periodsOps : Ops (periods p) where
  res h g f := (tensorCoeff (BT.lower h)).toAddMonoidHom.comp
    ((tensorCoeff (BT.map p _ (galInt g))).toAddMonoidHom.comp
      ((f.pullET p _).baseChange _).toAddMonoidHom)
  shift {_ X} _ _ _ h :=
    ((X.shiftETX (SFT.forget _) p h).toLinearMap.baseChange _).toAddMonoidHom
  cross h := Et.toBiAdd (tensorPair _ (Cell.crossET p h))

-- The next definition and lemmas isolate conversions between definitionally equal forms of
-- the period groups, which NanoDa can only compare cheaply on their own.
variable {p} {L : ℕ} {X Y : Cell (Sch p)} {i j k s : ℤ}

private def toPC (x : periodsZ p L X i) : PC p L ⊗[ℤ_[p]] X.ETZ p i := x

private lemma pay_toPC (x : periodsZ p L X i) :
    ((pay L).toAddMonoidHom x : periods p L X i) = pay L (toPC x) := rfl

private lemma shift_toPC (h : s + j = i) (x : periodsZ p L (X.shift s) i) :
    toPC ((periodsZOps p).shift h x) =
      (X.shiftETZX (SFT.forget _) p h).toLinearMap.baseChange _ (toPC x) := rfl

private lemma shift_periods (h : s + j = i) (x : TC p L ⊗[ℚ_[p]] (X.shift s).ET p i) :
    (periodsOps p).shift h x = (X.shiftETX (SFT.forget _) p h).toLinearMap.baseChange _ x := rfl

private lemma cross_toPC (h : i + j = k) (x : periodsZ p L X i) (y : periodsZ p L Y j) :
    toPC ((periodsZOps p).cross h x y) =
      tensorPair _ (Cell.crossETZ p h) (toPC x) (toPC y) := rfl

private lemma cross_periods (h : i + j = k) (x : TC p L ⊗[ℚ_[p]] X.ET p i)
    (y : TC p L ⊗[ℚ_[p]] Y.ET p j) :
    (periodsOps p).cross h x y = tensorPair _ (Cell.crossET p h) x y := rfl

-- `pay_shift` again, with the cells over `Sch p` rather than over the category it abbreviates.
private lemma pay_shift_sch (h : s + j = i) (x : PC p L ⊗[ℤ_[p]] (X.shift s).ETZ p i) :
    pay L ((X.shiftETZX (SFT.forget _) p h).toLinearMap.baseChange _ x) =
      (X.shiftETX (SFT.forget _) p h).toLinearMap.baseChange _ (pay L x) :=
  tensorUp_baseChange ..

private lemma pay_morph_shift (h : s + j = i) (x : periodsZ p L (X.shift s) i) :
    ((pay L).toAddMonoidHom ((periodsZOps p).shift h x) : periods p L X j) =
      (periodsOps p).shift h ((pay L).toAddMonoidHom x) :=
  (pay_toPC _).trans ((congrArg (fun t => pay L t) (shift_toPC h x)).trans
    ((pay_shift_sch h (toPC x)).trans ((shift_periods h _).symm.trans
      (congrArg (fun t => (periodsOps p).shift h t) (pay_toPC x).symm))))

private lemma pay_morph_cross (h : i + j = k) (x : periodsZ p L X i) (y : periodsZ p L Y j) :
    ((pay L).toAddMonoidHom ((periodsZOps p).cross h x y) : periods p L (X ⊗ Y) k) =
      (periodsOps p).cross h ((pay L).toAddMonoidHom x) ((pay L).toAddMonoidHom y) :=
  (pay_toPC _).trans ((congrArg (fun t => pay L t) (cross_toPC h x y)).trans
    ((pay_cross h (toPC x) (toPC y)).trans ((cross_periods h _ _).symm.trans
      (congrArg₂ (fun t u => (periodsOps p).cross h t u) (pay_toPC x).symm (pay_toPC y).symm))))

variable (p)

lemma pay_morph : Morph (periodsZOps p) (periodsOps p)
    (fun L _ _ => (pay L).toAddMonoidHom) where
  res h g f x := by
    change pay _ (tensorCoeff (pushPC h _ g) _) = _
    rw [pushPC, tensorCoeff_comp, pay_lower]
    exact congrArg (tensorCoeff (BT.lower h)) (pay_along g f x)
  shift h x := pay_morph_shift h x
  cross h x y := pay_morph_cross h x y

lemma periods_bijective (L X i) (n : ℕ) :
    Function.Bijective fun y : periods p L X i => p ^ n • y := by
  change Function.Bijective fun y : TC p L ⊗[ℚ_[p]] X.ET p i => p ^ n • y
  simp_rw [← Nat.cast_smul_eq_nsmul ℚ_[p]]
  exact (isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))).smul_bijective

end Weave
end OAI.NumberTheory.Transcendence.Deep
