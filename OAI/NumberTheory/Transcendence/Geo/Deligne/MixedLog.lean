module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurity
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLeray
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Geo.Log.Constants
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Mixed Hodge theory from logarithmic purity

Set up the comparison to smooth forms for the whole diagram
of good pairs. For any integrator we obtain strictness for F and
weights and a criterion for opposition via the unfiltered comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Geo.MixedLog

open Analytic Deligne DiffSpace SnPair

attribute [local implicit_reducible] openF barF

variable {K : Type} [Field K] (s : K →+* ℂ)

abbrev T := (anSites s).pre (barF _)
abbrev S := (anSites s).pre (openF _)
abbrev B : Coeffs (S s) := (S s).constants ℂ
abbrev j : (S s).Map (T s) := (anSites s).preMap (snOpen _)

@[implicit_reducible] def L : Coeffs (T s) :=
  deRham.coeffs (logHolSpaces s)

def w : (L s).WFil := weightCoeffs _

open AlgebraicGeometry
abbrev onOpen := openF _ ⋙ SFT.anPlotFunctor (Sp.pt s)

@[implicit_reducible] def H : Coeffs (S s) :=
  deRham.coeffs (SnPair.openF _ ⋙ holSpaces s)

@[implicit_reducible] def R : Coeffs (S s) :=
  (PlotCat.smoothCoeffs .hol).pre (onOpen s)

def log : (L s).Arrow (H s) :=
  deRham.nat (spacesOpenHol s)

def u : (H s).Hom (R s) :=
  PlotCat.holToSmooth.cxHom.pre (onOpen s)

def a : (L s).Arrow (R s) :=
  (u s).arrow.comp (log s)

def co : (B s).Hom (H s) :=
  PlotCat.holConst.single.pre (onOpen s)

def b : (B s).Hom (R s) :=
  (PlotCat.smoothConst _).single.pre (onOpen s)

def σ : (R s).Hom (R s) :=
  (PlotCat.smoothBar _).cxHom.pre (onOpen s)

def c : (B s).Hom (B s) :=
  Coeffs.Hom.const _ (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)

lemma log_base : (log s).base = j s := rfl

lemma a_base : (a s).base = j s :=
  (Sites.Map.comp_id (log s).base).trans (log_base s)

lemma invol : (σ s).comp (σ s) = Coeffs.Hom.id _ :=
  congrArg (fun t => (CDGACoeffs.Map.cxHom t).pre (onOpen s)) (PlotCat.smoothBar_twice _)

lemma comm : (σ s).comp (b s) = (b s).comp (c s) := by
  apply Coeffs.Hom.arrow_injective
  rw [Coeffs.Hom.comp_arrow,Coeffs.Hom.comp_arrow]
  exact congrArg (fun t => Coeffs.Arrow.pre t (onOpen s)) (PlotCat.smoothBar_const _).single

lemma u_co : (u s).comp (co s) = b s := by
  have e : PlotCat.holToSmooth.cxHom.comp PlotCat.holConst.single =
      (PlotCat.smoothConst _).single := by
    apply Coeffs.Hom.arrow_injective
    rw [Coeffs.Hom.comp_arrow]
    refine PlotCat.holToSmooth_const.single.trans ?_
    change Coeffs.Arrow.comp _ (Coeffs.Arrow.const (Sites.Map.id _)
      (Cx.single.map 0 (AddMonoidHom.id ℂ))) = _
    rw [Cx.single.map_id, Coeffs.Arrow.const_id, Coeffs.Arrow.comp_id]
  exact congrArg (fun t => Coeffs.Hom.pre t (onOpen s)) e

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg Geom.pushCx

lemma u_qiso : (u s).rg.Qiso :=
  fun Y => (Form.shOfHol_qiso (Y.unop.U.pt (Sp.pt s))).rg

lemma pure [LogPurity] : Coeffs.Log.PureOpen (w s) (j s) (a s) (σ s) (b s) (c s) where
  nonneg Y := Form.sh_isGE (Y.U.pt (Sp.pt s))
  nonnegB _ _ := Cx.single.isGE
  invol := invol s
  base := a_base s
  comm := comm s
  qiso Y := Form.shConst_qiso (Y.U.pt (Sp.pt s))
  opposed Y := LogPurity.opposed Y (Sp.pt s)

/-- Package the consequences. -/
structure Outcome {J : Type*} [Category* J] (I : Integrator J)
    {L H B : J ⥤ Cx} {F : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (F p) L)
    (co : Cx.NatX B H) (c : Cx.NatX B B) (t : FilTest B) : Prop where
  inj_F (p n) : Injective (I.hmap (inc p) n)
  inj_W (w n) : Injective (I.hmap (t.inc w) n)
  identify {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℤ}
    (e : V ≃+ I.H n B) (κ : V → V)
    {W P Q : ℤ → Submodule ℂ V}
    (hw : ∀ w x, x ∈ W w ↔ ∃ y, I.hmap (t.inc w) n y = I.hmap t.via n (e x))
    (hp : ∀ p x z, I.hmap log n z = I.hmap co n (e x) →
      (x ∈ P p ↔ ∃ y, I.hmap (inc p) n y = z))
    (hk : ∀ x, I.hmap c n (e x) = e (κ x))
    (hq : ∀ p x, x ∈ Q p ↔ κ x ∈ P p) :
    Groups.IsOpposed W P Q

/-- Transport an `Outcome` along equalities of the functors and heterogeneous
equalities of the maps (generic, so cheap for the kernel). -/
private theorem Outcome.congr {J : Type*} [Category* J] {I : Integrator J}
    {L L' H H' B B' : J ⥤ Cx} {F F' : ℤ → J ⥤ Cx}
    (eL : L = L') (eH : H = H') (eB : B = B') (eF : F = F')
    {log : Cx.NatX L H} {log' : Cx.NatX L' H'}
    {inc : ∀ p, Cx.NatX (F p) L} {inc' : ∀ p, Cx.NatX (F' p) L'}
    {co : Cx.NatX B H} {co' : Cx.NatX B' H'} {c : Cx.NatX B B} {c' : Cx.NatX B' B'}
    {t : FilTest B} {t' : FilTest B'}
    (hlog : HEq log log') (hinc : ∀ p, HEq (inc p) (inc' p)) (hco : HEq co co')
    (hc : HEq c c') (ht : HEq t t') (h : Outcome I log inc co c t) :
    Outcome I log' inc' co' c' t' := by
  subst eL eH eB eF
  cases hlog; cases hco; cases hc; cases ht
  obtain rfl : inc = inc' := funext fun p => eq_of_heq (hinc p)
  exact h

/-- Natural transformations agreeing componentwise (up to equalities of
source and target), so that the kernel only compares components. -/
private theorem natX_heq {C : Type*} [Category* C] {A₁ A₂ B₁ B₂ : C ⥤ Cx.{0}}
    (eA : A₁ = A₂) (eB : B₁ = B₂) {f₁ : Cx.NatX A₁ B₁} {f₂ : Cx.NatX A₂ B₂}
    (h : ∀ i, HEq (f₁.app i) (f₂.app i)) : HEq f₁ f₂ := by
  subst eA eB
  exact heq_of_eq (Cx.NatX.ext fun i => eq_of_heq (h i))

/-- Generic form of `hlog` (the kernel compares the two sides componentwise,
once, for an abstract sheaf theory). -/
private theorem hyper_nat_heq {A J : Type*} [Category* A] [Category* J]
    (S : DiffSpace.SheafTheory) {X : A ⥤ DiffSpace} {Y : J ⥤ DiffSpace} {G : J ⥤ A}
    (η : G ⋙ X ⟶ Y) :
    HEq (S.nat η).rg
      (show Cx.NatX (S.hyper.eval Y) (G.op ⋙ S.hyper.eval X) from S.hyper.nat η) :=
  natX_heq (S.hyper_eval Y).symm
    ((S.hyper_eval (G ⋙ X)).symm.trans (S.hyper.eval_reindex X G)) fun _ => HEq.rfl

/-- Generic form of `hinc`. -/
private theorem hyper_cut_heq {J : Type*} [Category* J]
    (S : DiffSpace.SheafTheory) (Y : J ⥤ DiffSpace) (p : ℤ) :
    HEq ((S.coeffs Y).cut p).ι.rg ((S.cut p).ι.hyper.eval Y) :=
  natX_heq ((S.cut p).sh.hyper_eval Y).symm (S.hyper_eval Y).symm fun _ => HEq.rfl

def conjugate : Cx.NatX ((anSites s).constants ℂ).Rsections
    ((anSites s).constants ℂ).Rsections :=
  (Coeffs.Hom.const (anSites s) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg

private theorem eL : (L s).Rsections = LogHol s :=
  (deRham.hyper_eval (logHolSpaces s)).symm

private theorem eH : (H s).Rsections = (SnPair.openF _).op ⋙ Hol s :=
  (deRham.hyper_eval (SnPair.openF _ ⋙ holSpaces s)).symm.trans
    (deRham.hyper.eval_reindex (holSpaces s) (SnPair.openF _))

private theorem eB : (B s).Rsections =
    restrictBasis ((SFT.anFunctor (Sp.pt s)).op ⋙ Betti.sheafTheory ℂ) := rfl

private theorem eF : (fun p => ((L s).cut p).cx.Rsections) = LogHolF s :=
  funext fun p => ((formDegree p).sh.hyper_eval (logHolSpaces s)).symm

private theorem hlog : HEq (log s).rg (LogHolOpen s) :=
  hyper_nat_heq deRham (spacesOpenHol s)

private theorem hinc (p : ℤ) : HEq ((L s).cut p).ι.rg (LogHolinc s p) :=
  hyper_cut_heq deRham (logHolSpaces s) p

private theorem hco : HEq (co s).rg (restrictMap (toHol s)) :=
  natX_heq (eB s) (eH s) fun _ => HEq.rfl

private theorem hc : HEq (c s).rg (restrictMap (conjugate s)) := HEq.rfl

private theorem ht : HEq ((j s).weightTest (B s)) (snTest ((anSites s).constants ℂ)) := HEq.rfl

variable [LogPurity] (I : Integrator (SNC K)ᵒᵖ)

section

attribute [local irreducible] L H R log u b co σ c

private theorem raw :
    Outcome I (log s).rg (fun p => ((L s).cut p).ι.rg)
      (co s).rg (c s).rg ((j s).weightTest (B s)) where
  inj_F := (pure s).injective_cut I
  inj_W := (pure s).injective_weight I
  identify {_} _ _ {n} e κ {_ _ _} hw hp hk hq := by
    refine (pure s).identify I e κ hw ?_ hk hq
    intro p x z g
    refine hp p x z ?_
    have hi : Injective (I.hmap (u s).rg n) := (I.qiso (u_qiso s) n).1
    rw [a, Coeffs.Arrow.rg_comp, Coeffs.Hom.rg_arrow, ← u_co,
      Coeffs.Hom.rg_comp, I.hmap_comp, I.hmap_comp] at g
    exact hi g

end

theorem outcome :
    Outcome I (LogHolOpen s) (LogHolinc s)
      (restrictMap (toHol s)) (restrictMap (conjugate s)) (snTest ((anSites s).constants ℂ)) :=
  Outcome.congr (eL s) (eH s) (eB s) (eF s) (hlog s) (hinc s) (hco s) (hc s) (ht s) (raw s I)

end OAI.NumberTheory.Transcendence.Geo.MixedLog
