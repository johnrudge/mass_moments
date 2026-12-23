module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPEvalAction
public import OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveEt
public import OAI.NumberTheory.Transcendence.Deep.Integral.PeriodCup
public import OAI.NumberTheory.Transcendence.Deep.Integral.PrimitiveSpec

/-! Integral periods preserve operations when recorded in plus. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local PM Weave Cell

attribute [local irreducible] PM.tray TraySh.U TraySh.U.map TraySh.U.base
attribute [local irreducible] CxSh.Arrow.rg CxSh.god

variable (p : ℕ) [Fact p.Prime]

abbrev batch (n : ℕ) : (periodsZ p).Map (plusH p n) :=
  fun L => PM.period p (fine L) n (baseO p)

attribute [local irreducible] Et.pull Et.post CxSh.sectionCx

private lemma pullzet {S T : Scheme.{0}} {u : S ⟶ T} {X : Cell (SFT S)} {Y : Cell (SFT T)}
    (f : Along X Y u) {i : ℤ} (x : Y.ETZ p i)
    (y : (Y.map (SFT.baseChangeFunctor u)).ETZ p i)
    (e : Y.mapETZX (SFT.baseChangeFunctor u) (SFT.forget S) p i y =
      Y.natETZX p i (SFT.cartNat (𝟭 _) u).toNat x) :
    f.pullETZ p i x = pullETZX (SFT.forget S) p i f.hom y := by
  apply ATower.Lim.ext; intro n
  change (f.pull (Et.bc u (ZMod (p^n)))).H i (x n) = _
  rw [Along.pull_eq, Cx.Hom.comp_H, cohAlong, Cx.Hom.comp_H]
  refine congrArg ((Cell.pull _ f.hom).H i) ?_
  refine (Cx.isoH (Y.cohMapIso _ _) i).symm_apply_eq.mpr ?_
  exact congrArg (fun t => t n) e.symm

variable {p} {L K n : ℕ} {X Y : Cell (Sch p)} {i : ℤ} (h : (K : ℕ∞) ≤ L) (g : GQp p)

private lemma res_v (f : Along X Y (Sp.map g.toRingHom)) (w : (V p n L).hcell Y i) :
    (vAct p n).ops.res h g f w =
      (V p n K).hpull f.hom i
        (((V p n K).hpre (bc g) Y i).symm ((moveV n h g).hcell Y i w)) := by
  change (f.pull ((vAct p n).res h g)).H i w = _
  rw [Along.pull_eq, Cx.Hom.comp_H, cohAlong, Cx.Hom.comp_H]
  rfl

open PP

attribute [local irreducible] Coeffs.Arrow.hcell

private lemma pull_lower {J : Type*} [Category* J] {Y : Cell J}
    {G H : J ⥤ PairScheme} [Admissible p G] [Admissible p H]
    {R : Type} [CommRing R] [FontaineBase p R]
    {u : ValBase G R} {v : ValBase H R}
    {s t : Cut} (k : t ≤ s) (η : G ⟶ H) (σ : R →+* R)
    (w : v.pull η = u.pre σ)
    (a : PD p R s.len ⊤) (x : Y.ETZX (left H) p i) :
    ((pullPlus p t n η).arrow.comp
      (lowerPlus p H k (le_refl n)).arrow).hcell Y i
        (period p s n v Y i (a ⊗ₜ[ℤ_[p]] x)) =
      period p t n u Y i (PD.lower (Cut.len_mono k) le_rfl (PD.map p _ _ σ a)
        ⊗ₜ[ℤ_[p]] Y.natETZX p i (leftMap η) x) := by
  rw [TrayCoeffs.Arrow.hcell_comp_apply, TrayCoeffs.Map.arrow_hcell,
    TrayCoeffs.Map.arrow_hcell, PM.lower_period, PM.pull_period
      _ _ _ _ _ _ _ w, tensorCoeff_tmul, LinearMap.baseChange_tmul,
    tensorCoeff_tmul, PD.mapAlg_apply, PD.lowerAlg_apply, ← PD.lower_map]

private lemma hpre_tmul {I J : Type*} [Category* I] [Category* J] {G : J ⥤ PairScheme}
    [Admissible p G] {R : Type} [CommRing R] [FontaineBase p R] {s : Cut} (u : ValBase G R)
    (F : I ⥤ J) (X : Cell I) (a : PD p R s.len ⊤) (y : (X.map F).ETZX (left G) p i) :
    (vPlus p s n G).hpre F X i (period p s n u _ i (a ⊗ₜ[ℤ_[p]] y)) =
      period p s n (u.reindex F) X i (a ⊗ₜ[ℤ_[p]] X.mapETZX F (left G) p i y) := by
  rw [PM.hpre_period, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]

-- The next definition and lemmas isolate conversions between definitionally equal forms of
-- the étale groups, which NanoDa can only compare cheaply on their own.
private def toAr (x : X.ETZ p i) : X.ETZX (left (arith p)) p i := x

private def ofAr (x : X.ETZX (left (arith p)) p i) : X.ETZ p i := x

private lemma batch_toAr (a : PC p L) (x : X.ETZ p i) :
    batch p n L X i (a ⊗ₜ[ℤ_[p]] x) =
      PM.period p (fine L) n (baseO p) X i (a ⊗ₜ[ℤ_[p]] toAr x) := rfl

private lemma batch_ofAr (a : PC p L) (x : X.ETZX (left (arith p)) p i) :
    PM.period p (fine L) n (baseO p) X i (a ⊗ₜ[ℤ_[p]] x) =
      batch p n L X i (a ⊗ₜ[ℤ_[p]] ofAr x) := rfl

private lemma moveV_hcell (w : (vPlus p (fine L) n (arith p)).hcell Y i) :
    (moveV n h g).hcell Y i w =
      ((pullPlus p (fine K) n (twist g)).arrow.comp
        (lowerPlus p (arith p) (fine_le h) (le_refl n)).arrow).hcell Y i w := rfl

private lemma move_batch_ar (a : PC p L) (x : Y.ETZX (left (arith p)) p i) :
    (moveV n h g).hcell Y i (PM.period p (fine L) n (baseO p) Y i (a ⊗ₜ[ℤ_[p]] x)) =
      PM.period p (fine K) n ((baseO p).reindex (bc g)) Y i
        (pushPC h le_rfl g a ⊗ₜ[ℤ_[p]] Y.natETZX p i (leftMap (twist g)) x) :=
  (moveV_hcell h g _).trans (pull_lower (J := Sch p) (G := bc g ⋙ arith p) (H := arith p)
    (fine_le h) (twist g) (PP.onInt g) (baseO_twist g) a x)

private lemma move_batch_tm (a : PC p L) (x : Y.ETZ p i) :
    (moveV n h g).hcell Y i (batch p n L Y i (a ⊗ₜ[ℤ_[p]] x)) =
      PM.period p (fine K) n ((baseO p).reindex (bc g)) Y i
        (pushPC h le_rfl g a ⊗ₜ[ℤ_[p]] Y.natETZX p i (leftMap (twist g)) x) :=
  (congrArg ((moveV n h g).hcell Y i) (batch_toAr a x)).trans (move_batch_ar h g a (toAr x))

private lemma V_hpre (w : (V p n K).hcell (Y.map (bc g)) i) :
    (V p n K).hpre (bc g) Y i w =
      (vPlus p (fine K) n (arith p)).hpre (I := Sch p) (J := SchFT (Qpbar p))
        (bc g) Y i w := rfl

private lemma hpre_batch (b : PC p K) (y : Cell.ETZX (C := SchFT (Qpbar p))
      (Y.map (D := SchFT (Qpbar p)) (bc g)) (left (arith p)) p i) :
    (V p n K).hpre (bc g) Y i (batch p n K (Y.map (bc g)) i (b ⊗ₜ[ℤ_[p]] ofAr y)) =
      PM.period p (fine K) n ((baseO p).reindex (bc g)) Y i
        (b ⊗ₜ[ℤ_[p]] Y.mapETZX (D := SchFT (Qpbar p)) (bc g) (left (arith p)) p i y) :=
  (congrArg ((V p n K).hpre (bc g) Y i) (batch_ofAr b y).symm).trans
    ((V_hpre g _).trans (hpre_tmul (I := Sch p) (J := SchFT (Qpbar p)) (G := arith p)
      (R := O p) (s := fine K) (n := n) (baseO p) (bc g) Y b y))

private lemma hpull_batch {X' : Cell (Sch p)} (f : X.Hom X') (b : PC p K) (y : X'.ETZ p i) :
    (V p n K).hpull f i (batch p n K X' i (b ⊗ₜ[ℤ_[p]] y)) =
      batch p n K X i (b ⊗ₜ[ℤ_[p]] pullETZX (SFT.forget _) p i f y) := by
  refine (PM.hpull_period _ _ _ _ _ _).trans ?_
  apply congrArg (period p (fine K) n (baseO p) X i)
  exact LinearMap.baseChange_tmul ..

private lemma pullzet_ar (f : Along X Y (Sp.map g.toRingHom)) (x : Y.ETZ p i)
    (y : Cell.ETZX (C := SchFT (Qpbar p))
      (Y.map (D := SchFT (Qpbar p)) (bc g)) (left (arith p)) p i)
    (e : Y.mapETZX (D := SchFT (Qpbar p)) (bc g) (left (arith p)) p i y = Y.natETZX p i (leftMap (twist g)) (toAr x)) :
    f.pullETZ p i x = pullETZX (SFT.forget _) p i f.hom (ofAr y) :=
  pullzet p f x (ofAr y) e

private lemma move_batch_lift (a : PC p L) (x : Y.ETZ p i)
    (y : Cell.ETZX (C := SchFT (Qpbar p))
      (Y.map (D := SchFT (Qpbar p)) (bc g)) (left (arith p)) p i)
    (hy : Y.mapETZX (D := SchFT (Qpbar p)) (bc g) (left (arith p)) p i y =
      Y.natETZX p i (leftMap (twist g)) (toAr x)) :
    (moveV n h g).hcell Y i (batch p n L Y i (a ⊗ₜ[ℤ_[p]] x)) =
      (V p n K).hpre (bc g) Y i
        (batch p n K (Y.map (bc g)) i (pushPC h le_rfl g a ⊗ₜ[ℤ_[p]] ofAr y)) := by
  rw [batch_toAr, move_batch_ar, hpre_batch, hy]

private lemma hpull_lift (f : Along X Y (Sp.map g.toRingHom)) (b : PC p K) (x : Y.ETZ p i)
    (y : Cell.ETZX (C := SchFT (Qpbar p))
      (Y.map (D := SchFT (Qpbar p)) (bc g)) (left (arith p)) p i)
    (hy : Y.mapETZX (D := SchFT (Qpbar p)) (bc g) (left (arith p)) p i y =
      Y.natETZX p i (leftMap (twist g)) (toAr x)) :
    (V p n K).hpull (show X ⟶ Y.map (bc g) from f.hom) i
        (batch p n K (Y.map (bc g)) i (b ⊗ₜ[ℤ_[p]] ofAr y)) =
      batch p n K X i (b ⊗ₜ[ℤ_[p]] f.pullETZ p i x) :=
  (hpull_batch f.hom _ (ofAr y)).trans (congrArg (fun t => batch p n K X i
    (b ⊗ₜ[ℤ_[p]] t)) (pullzet_ar g f x y hy).symm)

private lemma res_batch_tm (f : Along X Y (Sp.map g.toRingHom)) (a : PC p L) (x : Y.ETZ p i) :
    (vAct p n).ops.res h g f (batch p n L Y i (a ⊗ₜ[ℤ_[p]] x)) =
      batch p n K X i (pushPC h le_rfl g a ⊗ₜ[ℤ_[p]] f.pullETZ p i x) := by
  obtain ⟨y, hy⟩ := (Y.mapETZX (D := SchFT (Qpbar p)) (bc g) (left (arith p)) p i).surjective
    (Y.natETZX p i (leftMap (twist g)) (toAr x))
  refine (res_v h g f _).trans ((congrArg (fun w => (V p n K).hpull f.hom i w)
    ((congrArg ((V p n K).hpre (bc g) Y i).symm (move_batch_lift h g a x y hy)).trans
      (AddEquiv.symm_apply_apply _ _))).trans (hpull_lift g f _ x y hy))

private def toP (x : periodsZ p L X i) : Periods p (fine L) (arith p) (O p) X i := x

private lemma batch_toP (x : periodsZ p L X i) :
    batch p n L X i x = PM.period p (fine L) n (baseO p) X i (toP x) := rfl

section Generic
variable {J : Type*} [Category* J] {G : J ⥤ PairScheme} [Admissible p G]
variable {R : Type} [CommRing R] [FontaineBase p R] {s : Cut} (u : ValBase G R)

variable [CartesianMonoidalCategory J]

private def crossP {X Y : Cell J} {j k : ℤ} (h : i + j = k) (x : Periods p s G R X i)
    (y : Periods p s G R Y j) : Periods p s G R (MonoidalCategory.tensorObj X Y) k :=
  tensorPair _ (Cell.crossETZX (left G) p h) x y

private lemma period_crossP {X Y : Cell J} {j k : ℤ} (h : i + j = k)
    (x : Periods p s G R X i) (y : Periods p s G R Y j) :
    period p s n u (MonoidalCategory.tensorObj X Y) k (crossP h x y) =
      ((vPlus p s n G).cdga.cup.rg.cross.cell X Y).H h
        (period p s n u X i x) (period p s n u Y j y) :=
  PM.period_tensorPair p s n u h x y

end Generic

-- The shift with the functor as a parameter. `left (arith p)` and `SFT.forget _` are definitionally
-- equal; with this definition on both sides a kernel only has to compare these two functors.
private def shiftAt (F : Sch p ⥤ Scheme.{0}) {s j : ℤ} (h : s + j = i)
    (x : PC p L ⊗[ℤ_[p]] (X.shift s).ETZX F p i) : PC p L ⊗[ℤ_[p]] X.ETZX F p j :=
  (X.shiftETZX F p h).toLinearMap.baseChange (PC p L) x

private lemma shift_forget {s j : ℤ} (h : s + j = i) (x : periodsZ p L (X.shift s) i) :
    (periodsZOps p).shift h x = shiftAt (SFT.forget _) h x := rfl

private lemma shiftAt_toP {s j : ℤ} (h : s + j = i) (x : periodsZ p L (X.shift s) i) :
    (shiftAt (SFT.forget _) h x : Periods p (fine L) (arith p) (O p) X j) =
      shiftAt (left (arith p)) h (toP x) := rfl

private lemma toP_eq (x : periodsZ p L X i) : toP x = x := rfl

private lemma shiftAt_left {s j : ℤ} (h : s + j = i)
    (x : Periods p (fine L) (arith p) (O p) (X.shift s) i) :
    shiftAt (left (arith p)) h x = (X.shiftETZX (left (arith p)) p h).toLinearMap.baseChange
        (PD p (O p) (fine L).len ⊤) x := rfl

private lemma shift_toP {s j : ℤ} (h : s + j = i) (x : periodsZ p L (X.shift s) i) :
    toP ((periodsZOps p).shift h x) =
      (X.shiftETZX (left (arith p)) p h).toLinearMap.baseChange
        (PD p (O p) (fine L).len ⊤) (toP x) :=
  (congrArg toP (shift_forget h x)).trans ((toP_eq _).trans
    ((shiftAt_toP h x).trans (shiftAt_left h (toP x))))

private lemma vAct_shift {s j : ℤ} (h : s + j = i) (w : (V p n L).hcell (X.shift s) i) :
    (vAct p n).ops.shift h w =
      X.HShift (vPlus p (fine L) n (arith p)).cdga.cx.Rsections h w := rfl

private lemma cross_toP {j k : ℤ} (h : i + j = k) (x : periodsZ p L X i)
    (y : periodsZ p L Y j) :
    toP ((periodsZOps p).cross h x y) = crossP h (toP x) (toP y) := rfl

private lemma vAct_cross {j k : ℤ} (h : i + j = k) (x : (V p n L).hcell X i)
    (y : (V p n L).hcell Y j) :
    (vAct p n).ops.cross h x y =
      ((vPlus p (fine L) n (arith p)).cdga.cup.rg.cross.cell X Y).H h x y := rfl

private lemma batch_shift {s j : ℤ} (h : s + j = i) (x : periodsZ p L (X.shift s) i) :
    batch p n L X j ((periodsZOps p).shift h x) =
      (vAct p n).ops.shift h (batch p n L (X.shift s) i x) :=
  (batch_toP _).trans ((congrArg (PM.period p (fine L) n (baseO p) X j) (shift_toP h x)).trans
    ((PM.shift_period p (fine L) n (baseO p) h (toP x)).symm.trans
      ((vAct_shift h (PM.period p (fine L) n (baseO p) (X.shift s) i (toP x))).symm.trans
        (congrArg (fun w => (vAct p n).ops.shift h w) (batch_toP x).symm))))

private lemma batch_cross {j k : ℤ} (h : i + j = k) (x : periodsZ p L X i)
    (y : periodsZ p L Y j) :
    batch p n L (MonoidalCategory.tensorObj X Y) k ((periodsZOps p).cross h x y) =
      (vAct p n).ops.cross h (batch p n L X i x) (batch p n L Y j y) :=
  (batch_toP _).trans ((congrArg (PM.period p (fine L) n (baseO p)
    (MonoidalCategory.tensorObj X Y) k) (cross_toP h x y)).trans
      ((period_crossP (baseO p) h (toP x) (toP y)).trans
        ((vAct_cross h (PM.period p (fine L) n (baseO p) X i (toP x))
          (PM.period p (fine L) n (baseO p) Y j (toP y))).symm.trans
            (congrArg₂ (fun u v => (vAct p n).ops.cross h u v)
              (batch_toP x).symm (batch_toP y).symm))))

private lemma res_periods (f : Along X Y (Sp.map g.toRingHom)) (a : PC p L) (x : Y.ETZ p i) :
    (periodsZOps p).res h g f (a ⊗ₜ[ℤ_[p]] x) =
      pushPC h le_rfl g a ⊗ₜ[ℤ_[p]] f.pullETZ p i x := by
  change tensorCoeff _ (((f.pullETZ p i).baseChange _) (a ⊗ₜ[ℤ_[p]] x)) = _
  rw [LinearMap.baseChange_tmul, tensorCoeff_tmul]

private lemma batch_res (f : Along X Y (Sp.map g.toRingHom)) (x : PC p L ⊗[ℤ_[p]] Y.ETZ p i) :
    batch p n K X i ((periodsZOps p).res h g f x) =
      (vAct p n).ops.res h g f (batch p n L Y i x) := by
  induction x with
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul a x => rw [res_batch_tm, res_periods]

variable (p)

lemma batch_morph (n : ℕ) :
    Morph (periodsZOps p) (vAct p n).ops (batch p n) where
  shift h x := batch_shift h x
  cross h x y := batch_cross h x y
  res h g f x := batch_res h g f x

lemma goodBase (X : Cell (Sch p)) : PM.Good (baseO p) X :=
  fun i => ⟨arSpace.toBase (incl p) (X.X i),
    inferInstanceAs (IsSFT (X.X i).π),
    inferInstanceAs (IsProper (𝟙 (Sp (O p)))), rfl⟩

/-- The comparison relation from arithmetic U to integral periods.
Match evaluations in plus at every precision. -/
def Stamp : (ASeries p).coh.Rel (periodsZ p) :=
  fun L X i a z => ∀ n, eval p n L X i a = batch p n L X i z

def Cash : (ASeries p).coh.Rel (periods p) :=
  fun L X i a t => ∃ z, Stamp p L X i a z ∧ pay L z = t

variable [PM.Primitive.{1,0}]

lemma correct (s : Cut) (X : Cell (Sch p)) (i : ℤ) :
    Correct p s (baseO p) X i :=
  Primitive.correct p s (goodBase p X) i

lemma stamp_good : Weave.Good (aAct p).ops (periodsZOps p) (Stamp p) :=
  Weave.Good.span (eval_morph p) (batch_morph p) (fun L X i x => by
    obtain ⟨z,h⟩ := (correct p (fine L) X i).realize
      (fun n => eval p n L X i x) (fun h => eval_compat h x)
    exact ⟨z, fun n => (h n).symm⟩)
    (fun L X i _ _ h => (correct p (fine L) X i).unique h)

lemma cash_good : Weave.Good (aAct p).ops (periodsOps p) (Cash p) :=
  (stamp_good p).comp (pay_morph p).good

end OAI.NumberTheory.Transcendence.Deep.Period
