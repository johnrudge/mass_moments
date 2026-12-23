module

public import OAI.NumberTheory.Transcendence.Deep.Relative.Lens
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPProjective

/-!
# Evaluation at Teichmüller points

Compare the basin of period tensors to the absolute period map pp.
We use pp's model compatibility: first making the identification of
the de Rham class and center (so a ticket exists), then identifying
the evaluation itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open MeasureET MumfordTate.M PM Arith.Local PX
open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

attribute [local instance] SchemeU.action
attribute [local irreducible] PM.tray TraySh.U TraySh.U.map TraySh.U.base
attribute [local irreducible] CxSh.Arrow.rg CxSh.sectionCx CxSh.god

open SchemeU Period

variable {p : ℕ} [Fact p.Prime]

section
variable {J : Type} [SmallCategory J] {A : Type} [CommRing A]
    {Z : J ⥤ SchFT (Qpbar p)}
    {M : J ⥤ SchFT A} {α : A →+* W p} {σ : A →+* Qpbar p}

/-- Generic (any base ring) identity behind `openClass_mapN`: the kernel then never compares
`DR` with the Godement sections at `Qpbar p`, where two ring instance paths meet. -/
lemma pin_symm_view_mapN {K : Type} [CommRing K] (Z : J ⥤ SchFT K) (Y : Cell J) (i : ℤ)
    (x : (Y.map Z).HN i) :
    (Piece.pin Z Y i (Geo.N K)).symm
      (ppViewDR Y i (LogFam.ofSFT (Sp K)) Z (ppDRView Y i (Z ⋙ LogFam.ofSFT (Sp K))
        (Y.mapN Z i x))) = x :=
  (Piece.pin Z Y i (Geo.N K)).symm_apply_apply x

lemma openClass_mapN (Y : Cell J) (i : ℤ) (x : (Y.map Z).HN i) :
    openClass Z Y i (ppDRView Y i (openUnits Z) (Y.mapN Z i x)) = (Y.map Z).fromN i x :=
  congrArg ((Y.map Z).fromN i) (pin_symm_view_mapN Z Y i x)

variable {j : spaceOf (fam Z) ⟶ plain M}
  (h : SchemeU.Over M (fam Z) (ident _) σ j) (e : generify α = σ)

include h e in
lemma overModel : OverModel (SchemeU.chart M) α (toLog j) := by
  intro i
  rw [geom_chart, e]
  exact (h i).trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- `ChartModel.wrapped`, viewed with Godement coefficients (generic, definitional). -/
lemma view_wrapped {B : Type} [CommRing B] {S : LogSch} {X : J ⥤ LogFam S} {s : S.X ⟶ Sp B}
    {τ : A →+* B} {k : spaceOf X ⟶ plain M} {m : ℕ}
    (h : SchemeU.Over M X s τ k) (r : Ready X m) (Y : Cell J) (i : ℤ) (y : (u M m).hcell Y i) :
    ppDRView Y i X (ChartModel.wrapped h r Y i y) = (h.pullD r).hcell Y i y :=
  rfl

lemma agrees {m : ℕ} (r : Ready (fam Z) m) (Y : Cell J) (i : ℤ)
    (y : (u M m).hcell Y i) :
    (overModel h e).Agrees (permits_units Z) m
      (ppDRView Y i (openUnits Z) (ChartModel.wrapped h r Y i y)) y := by
  subst σ
  change Matches (permits_units Z) (ppDRView Y i (openUnits Z) (ChartModel.wrapped h r Y i y))
    (((overModel h rfl).gen m).hcell Y i y)
  rw [view_wrapped]
  erw [Over.pullD, CDGACoeffs.Map.hcell_post]
  exact Matches.full (permits_units Z) (r.level (ident _)) _

include e in
lemma ticket (pp : PP) [pp.Model] {m : ℕ} (r : Ready (fam Z) m)
    (hs : ∀ i, Smooth (Z.obj i).π) (hp : ∀ i, IsProjective (Z.obj i).π)
    {l : LogCenters (Z ⋙ arith p) .small (totalLog (fam M))}
    (hl : OverCenter (SchemeU.chart M) α l) (sq : ∀ i, j.app i = l.inc i)
    {Y : Cell J} {i : ℤ} {x : (Y.map Z).HN i} {y : (u M m).hcell Y i}
    (hx : Y.mapN Z i x = ChartModel.wrapped h r Y i y) :
    Ticket pp m hl ((Y.map Z).fromN i x) y := by
  have ht : Ticket pp m hl (openClass Z Y i
      (ppDRView Y i (openUnits Z) (ChartModel.wrapped h r Y i y))) y :=
    pp.ticket (m := toLog j) hs hp sq hl (agrees h e r Y i y)
  have he := (openClass_mapN Y i x).symm.trans
    (congrArg (fun z => openClass Z Y i (ppDRView Y i (openUnits Z) z)) hx)
  exact he.symm ▸ ht

end

variable {S : Stage} {d : Side} {K : TraceKit S.base.line S.a}
    (D : ChartModel S p (chart S d))

namespace ClosedPt

variable (q : ClosedPt S p) (g : K.Arrow q.pt)

abbrev lens (d) : Lens S p d :=
  (q.planet g).lens (belt_sub d (q.mem g))

abbrev coord (d : Side) : Qpbar p := (q.lens g d).z

abbrev here (d : Side) : S.At (chart S d) q.x (q.coord g d) := (q.lens g d).atPt

abbrev param (d : Side) : ℤ[X] →+* W p := integralAt (p * q.w d)

lemma generify_param (d) :
    generify (q.param d) = integralAt (p * q.coord g d) := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim ..)
  rw [generify, RingHom.comp_apply, param, integralAt_X, integralAt_X, map_mul, map_natCast]
  exact congrArg (fun x : Qpbar p => p * x) ((q.w_val d).trans (q.pl_z d g).symm)

abbrev fiber := S.fibers q.x

abbrev centers : LogCenters (q.fiber ⋙ arith p) .small (totalLog (fam D.G)) :=
  (q.lens g d).centers D

lemma overCenter : OverCenter (SchemeU.chart D.G) (q.param d) (q.centers D g) := by
  intro i
  rw [geom_chart, q.generify_param g]
  exact D.pointCart_over (q.here g d) i

lemma square (i) :
    (D.pointCart (q.here g d)).toNat.app i = (q.centers D g).inc i :=
  Eq.refl (((D.pointCart (q.here g d)).app i).hom)

lemma fiber_report {m : ℕ} (b : Bound S (chart S d) m) (y : D.H m) :
    S.fiberD q.x q.hx (D.report b y) = (S.markCell.map (S.fibers q.x)).fromN S.r
      (S.placeN q.hx (q.here g d) (D.toBundle b y)) := by
  rw [ChartModel.report, S.fiberD_rat _ _ (q.here g d), Stage.placeD, LinearMap.comp_apply]
  rfl

lemma getTicket (pp : PP) [pp.Model] {m : ℕ} (b : Bound S (chart S d) m)
    (y : D.H m) :
    Ticket (Y := S.markCell) (i := S.r) pp m (q.overCenter D g)
      (S.fiberD q.x q.hx (D.report b y)) y := by
  rw [q.fiber_report D g]
  exact ticket (overCart (D.pointCart (q.here g d)))
    ((q.generify_param g d).trans (Stage.scale_at (prime p) _).symm) pp
    (ChartModel.ready_point b (q.here g d) q.hx)
    (S.smooth_atPt q.x q.hx) (S.projective_atPt q.x)
    (q.overCenter D g) (q.square D g) (D.mapN_placeN b (q.here g d) q.hx y)

variable (m n : ℕ)

lemma lift_param :
    (liftW p (Lens.cut m) n).comp (q.param d) = (q.lens g d).lift m n := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim ..)
  rw [RingHom.comp_apply, param, integralAt_X, map_mul, map_natCast, Lens.lift, liftParam_X]
  exact congrArg _ (q.teich_zs d g _ _).symm

lemma charting :
    ((baseW p).reindex q.fiber).evalChart p (Lens.cut m) n (q.param d) =
      (q.lens g d).charting m n := by
  rw [evalChart_const, q.lift_param g]; rfl

lemma evaluate :
    (q.overCenter D g).eval (Lens.cut m) n =
      (q.lens g d).evaluate D m n := by
  simp only [OverCenter.eval, ValBase.evalAlong, q.charting g]
  rfl

/-! As in `ClosedPt.toFiber`, the next definitions isolate conversions between definitionally
equal forms of the fiber cohomology, which NanoDa can only compare cheaply on their own. -/

/-- View integral classes on `S.markCell.map q.fiber` as classes on the fiber at `q.x`. -/
def ofMark (t : PP.PC p m ⊗[ℤ_[p]] (S.markCell.map q.fiber).ETZ p S.r) :
    PP.PC p m ⊗[ℤ_[p]] (S.atPt q.x).ETZ p S.r := t

/-- View period classes on the fiber at `q.x` as tokens at the planet. -/
def ofFiber (t : PP.PC p m ⊗[ℤ_[p]] (S.atPt q.x).ETZ p S.r) : Tokens (q.planet g) m := t

lemma toFiber_ofFiber (t : PP.PC p m ⊗[ℤ_[p]] (S.atPt q.x).ETZ p S.r) :
    q.toFiber g (q.ofFiber g m t) = t := rfl

lemma pay_ofMark (t : PP.PC p m ⊗[ℤ_[p]] (S.markCell.map q.fiber).ETZ p S.r)
    (pp : PP) (x : (S.atPt q.x).HD S.r)
    (e : pp.trunc (X := S.markCell.map q.fiber) m x = PP.pay m t) :
    pp.trunc (X := S.atPt q.x) m x = PP.pay m (q.ofMark m t) := e

/-- Base change of a map from the fiber at `x`, with all parameters explicit: a kernel can then
compare its values for definitionally equal parameters without unfolding the étale groups. -/
private def markMap {A : Type} [CommRing A] [Algebra ℚ A] (R : Type) [CommRing R]
    [FontaineBase p R] (x : A) (F : S.J ⥤ Scheme.{0})
    (e : (S.atPt x).ETZ p S.r ≃ₗ[ℤ_[p]] S.markCell.ETZX F p S.r)
    (t : PD p R (Cut.fine m).len ⊤ ⊗[ℤ_[p]] (S.atPt x).ETZ p S.r) :
    PD p R (Cut.fine m).len ⊤ ⊗[ℤ_[p]] S.markCell.ETZX F p S.r :=
  e.toLinearMap.baseChange _ t

private lemma baseChange_equiv {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) (t : A ⊗[R] M) :
    e.baseChange R A M N t = e.toLinearMap.baseChange A t := rfl

private lemma diagram_eq {d : Side} (L : Lens S p d) (t : L.tensors m) :
    L.diagram m t = markMap m L.R L.x (left L.pair) L.diagramEt t :=
  baseChange_equiv L.diagramEt t

private lemma markMap_ofMark (t : PP.PC p m ⊗[ℤ_[p]] (S.markCell.map q.fiber).ETZ p S.r) :
    (markMap m (q.lens g d).R (q.lens g d).x (left (q.lens g d).pair) (q.lens g d).diagramEt
        (q.ofFiber g m (q.ofMark m t)) :
      PM.Periods p (.fine m) (q.fiber ⋙ arith p) (O p) S.markCell S.r) =
        markMap m (O p) q.x (q.fiber ⋙ SFT.forget _)
          (S.markCell.mapETZX q.fiber (SFT.forget _) p S.r) (q.ofMark m t) := rfl

private lemma markMap_piece (t : PP.PC p m ⊗[ℤ_[p]] (S.markCell.map q.fiber).ETZ p S.r) :
    markMap m (O p) q.x (q.fiber ⋙ SFT.forget _)
        (S.markCell.mapETZX q.fiber (SFT.forget _) p S.r) (q.ofMark m t) =
      toPiece S.markCell S.r q.fiber m t := rfl

private lemma diagram_ofMark (t : PP.PC p m ⊗[ℤ_[p]] (S.markCell.map q.fiber).ETZ p S.r) :
    ((q.lens g d).diagram m (q.ofFiber g m (q.ofMark m t)) :
      PM.Periods p (.fine m) (q.fiber ⋙ arith p) (O p) S.markCell S.r) =
        toPiece S.markCell S.r q.fiber m t :=
  (diagram_eq m (q.lens g d) (q.ofFiber g m (q.ofMark m t))).trans
    ((q.markMap_ofMark g m t).trans (q.markMap_piece m t))

private lemma period_lens
    (y : PM.Periods p (.fine m) (q.fiber ⋙ arith p) (O p) S.markCell S.r) :
    PM.period p (Lens.cut m) n (q.lens g d).base S.markCell S.r y =
      PM.period p (.fine m) n ((baseO p).reindex q.fiber) S.markCell S.r y := rfl

lemma period_ofMark (t : PP.PC p m ⊗[ℤ_[p]] (S.markCell.map q.fiber).ETZ p S.r) :
    (q.lens g d).period m n (q.ofFiber g m (q.ofMark m t)) =
      PM.period p (.fine m) n ((baseO p).reindex q.fiber) S.markCell S.r
        (toPiece S.markCell S.r q.fiber m t) :=
  ((q.lens g d).period_apply m n _).trans ((q.period_lens g m n _).trans
    (congrArg (PM.period p (.fine m) n ((baseO p).reindex q.fiber) S.markCell S.r)
      (q.diagram_ofMark g m t)))

end ClosedPt

lemma basin_eq [Primitive.{0, 0}] (m : ℕ) (P : Planet S K p) (h : P ∈ cap d) (y : D.H m)
    (t : Tokens P m) (ht : ∀ n, (P.lens h).period m n t = (P.lens h).eval D m n y) :
    basin K D m P h y = t :=
  (P.sound m h).ext fun n => (basin_period D m P h n y).trans (ht n).symm

lemma basin_reflects [Primitive.{0, 0}] (pp : PP) [pp.Model] (m : ℕ)
    (b : Bound S (chart S d) m) :
    (basin K D m).Reflects pp b := by
  intro q g y
  obtain ⟨t, e, a⟩ := q.getTicket D g pp b y
  refine Eq.trans (congrArg (fun z => PP.pay (X := S.atPt q.x) (i := S.r) m (q.toFiber g z))
    (basin_eq D m (q.planet g) (belt_sub d (q.mem g)) y (q.ofFiber g m (q.ofMark m t))
      fun n => ?_)) ((congrArg (PP.pay m) (q.toFiber_ofFiber g m _)).trans
        (q.pay_ofMark m t pp _ e).symm)
  exact (q.period_ofMark g m n t).trans ((a n).trans
    (congrArg (fun f => f.hcell S.markCell S.r y) (q.evaluate D g m n)))

end OAI.NumberTheory.Transcendence.Deep.Rel
