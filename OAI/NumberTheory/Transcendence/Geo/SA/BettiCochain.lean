module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCompute
public import OAI.NumberTheory.Transcendence.Geo.SA.EffSpace
public import OAI.NumberTheory.Transcendence.Eff.Cx
public import OAI.NumberTheory.Transcendence.Eff.Finsets
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellBasicEff

/-! # Effective singular cochains

Evaluation, operations, coefficient change and pullback on singular
cochains, also for cells.

`open scoped OAI.NumberTheory.Transcendence.Effective.BettiEff`: representation of
continuous maps by `esa`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Effective.BettiEff
open Betti


scoped macro "BSpace " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Type) [TopologicalSpace $X] [SACode $X], $t)

scoped instance repCont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SACode X] [SACode Y] : ERep C(X,Y) :=
  ⟨fun f => esa f⟩

@[effect low] lemma cont : Can (BSpace X Y, SAINPUT f : C(X,Y), getE f) := by
  eff_intro' X Y f +h
  eff_apply h

@[effect] lemma cont_app [ESACombinators] :
    Can (BSpace X Y, INPUT f : C(X,Y), ECODE Z, SAINPUT g : Z → X,
      esa (fun z => f (g z))) := by
  eff_intro' X Y (f,h) Z g +_
  eff_change esa (fun x => f x) at h
  esa_eff

@[effect] lemma cmk :
    Can (BSpace X Y, SAINPUT f : X → Y, ALL h, getE (⟨f,h⟩ : C(X,Y))) := by
  eff_intro' X Y f +alg h
  eff_apply alg

section
variable [ESABase]

@[effect] lemma cid : Can (BSpace X, getE (ContinuousMap.id X)) := by
  eff_intro' X
  eff_change esa (fun x : X => x)
  eff

@[effect] lemma ccomp :
    Can (BSpace X Y Z, INPUT (f : C(Y,Z)) (g : C(X,Y)), getE (f.comp g)) := by
  eff_intro' X Y Z f g
  eff_change esa (fun x => f (g x))
  esa_eff

@[effect] lemma cconst :
    Can (BSpace X Y, ALL y : Y, esaC y ⟶ₑ getE (ContinuousMap.const X y)) := by
  eff_intro' X Y y +_
  eff_change esa (fun _ : X => y)
  esa_eff

@[effect] lemma ceq :
    Can (BSpace X Y, saQuant X ⟶ₑ saEq Y ⟶ₑ decEqE C(X,Y)) := by
  eff_intro' X Y f g
  rw [ContinuousMap.ext_iff]
  eff_apply esa.decide
  esa_eff

end

local macro "TOP " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : TopCat.{0}) [SACode $X], $t)

@[effect low] lemma top : Can (TOP X Y, SAINPUT f : X ⟶ Y, getE f) := by
  eff_intro' X Y f +h
  eff_apply h

@[effect] lemma top_app [ESACombinators] :
    Can (TOP X Y, INPUT f : X ⟶ Y, ECODE Z, SAINPUT g : Z → X,
      esa (fun z => f (g z))) := by
  eff_intro' X Y (f,h) Z g +_
  eff_change esa (fun x => f x) at h
  esa_eff

@[effect] lemma top_hom : Can (TOP X Y, INPUT f : X ⟶ Y, getE f.hom) := by
  eff_intro' X Y (f,h)
  eff_apply h

@[effect] lemma top_ofHom : Can (BSpace X Y, INPUT f : C(X,Y), getE (TopCat.ofHom f)) := by
  eff_intro' X Y (f,h)
  eff_apply h

@[effect] lemma top_concrete : Can (TOP X Y, INPUT f : X ⟶ Y,
    getE (ConcreteCategory.hom f)) := by
  eff_intro' X Y (f,h)
  eff_apply h

@[effect] lemma top_ofConcrete : Can (TOP X Y, INPUT f : C(X,Y),
    getE (ConcreteCategory.ofHom f : X ⟶ Y)) := by
  eff_intro' X Y (f,h)
  eff_apply h

section
variable [ESABase]

@[effect] lemma top_id : Can (TOP X, getE (𝟙 X)) := by
  eff_intro' X
  eff_change esa (fun x : X => x)
  eff

@[effect] lemma top_comp :
    Can (TOP X Y Z, INPUT (f : X ⟶ Y) (g : Y ⟶ Z), getE (f ≫ g)) := by
  eff_intro' X Y Z f g
  eff_change esa (fun x => g (f x))
  esa_eff

@[effect] lemma top_eq : Can (TOP X Y, saQuant X ⟶ₑ saEq Y ⟶ₑ decEqE (X ⟶ Y)) := by
  eff_intro' X Y f g
  have e : f = g ↔ f.hom = g.hom := ⟨fun h => by rw [h], fun h =>
    TopCat.ext (DFunLike.congr_fun h)⟩
  rw [e]
  eff

/-! ## Simplex -/

local macro "FIDX " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Type) [Fintype $X] [ERep $X], finData $X ⟶ₑ $t)




@[effect] lemma simplex_coe : Can (FIDX ι, esa (fun x : barycentricSimplex ι => ⇑x)) := by
  eff_intro' ι +_
  eff_change esa (fun x : barycentricSimplex ι => x.val)
  esa_eff

@[effect] lemma simplex_vertex :
    Can (FIDX ι, ALL [DecidableEq ι], INPUT i, esaC (BarycentricSimplex.vertex i : barycentricSimplex ι)) := by
  eff_intro' ι +_ i eff_stop
  eff_change esa (fun _ : Unit => BarycentricSimplex.vertex i)
  eff_apply esa.of_eval
  eff_intro (q, hq)
  eff_change esaC ((BarycentricSimplex.vertex i : barycentricSimplex ι).val q.1)
  eff_have c : getE q.1
  · eff_apply hq eff_fst
  have h : (BarycentricSimplex.vertex i : barycentricSimplex ι).val q.1 =
      (if i = q.1 then (1 : ℝ) else 0) := by
    simp [BarycentricSimplex.vertex, Pi.single_apply, eq_comm]
  rw [h]
  eff_cases hij : i = q.1
  · eff
  · rw [ite_eq_left hij]
    esa_eff
  · rw [ite_eq_right hij]
    esa_eff




@[effect] lemma get_vertex : Can (INPUT n, INPUT i : Fin (n+1), esaC (vertex i)) := by
  unfold Betti.vertex
  eff

end

/-! ## Simplicial cochains -/

scoped macro "BCoef " Bs:ident+ ", " t:term : term =>
  Bs.foldrM (init := t) fun B t =>
    `(ALL ($B:ident : Type) [AddCommGroup $B] [ERep $B], $t)

scoped macro "BSS " Ks:ident+ ", " t:term : term =>
  Ks.foldrM (init := t) fun K t =>
    `(ALL ($K:ident : SSet.{0}) [∀ i, ERep (SS.Gen $K i)], $t)

@[effect] lemma altSum_eff :
    Can (BCoef B, addGroupOps B ⟶ₑ INPUT n, getE (@altSum B _ n)) := by
  unfold altSum
  eff



def genEval {K : SSet.{0}} {B : Type} [AddCommGroup B] {i : ℤ} :
    (SS.cochain B K).E i ≃+ (SS.Gen K i → B) := .refl _


def faceGen (K : SSet.{0}) {n : ℕ} (i : Fin (n+2)) :
    SS.Gen K ((n+1 : ℕ) : ℤ) → SS.Gen K n :=
  K.δ i





/-! ## Singular cochains -/

/-- Singular simplices as generators. -/
def gen (X : Type) [TopologicalSpace X] (n : ℕ) {i : ℤ} (h : (n : ℤ) = i) :
    C(simplex n, X) ≃ SS.Gen (sing X) i := by subst i; exact .refl _





section

variable [ESABase]






end


/-! ## Cells -/

scoped macro "BDiag " C:ident Fs:(ppSpace ident)+ ", " t:term : term =>
  `(ALL ($C:ident : Type*) [Category* $C] ($[$Fs:ident]* : $C ⥤ TopCat.{0}), $t)

scoped macro "BRing " Bs:ident+ ", " t:term : term =>
  Bs.foldrM (init := t) fun B t => `(ALL ($B:ident : Type) [Ring $B] [ERep $B], $t)

section

variable [ESABase]

omit [ESABase] in
@[effect] lemma op_unop :
    Can (TOP X Y, INPUT f : X ⟶ Y, getE f.op.unop) := by
  simp
  eff



variable [FreeAbAPI]



/-- Cell indices represented, spaces with SACode. -/
scoped macro "BCell " C:term:max ppSpace F:term:max Xs:(ppSpace ident)+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Cell $C) [ERep (Cell.ι $X)]
         [∀ i, SACode (Functor.obj $F (Cell.X $X i) : TopCat.{0})], $t)



end











end OAI.NumberTheory.Transcendence.Effective.BettiEff
