module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Curve
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
public import OAI.NumberTheory.Transcendence.Geo.Betti.Prism
public import OAI.NumberTheory.Transcendence.Geo.Betti.Point
/-! # Homotopy transport for based maps -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma pathConnectedSpace_iff_Hzero :
    PathConnectedSpace X ↔ Function.Bijective (constClass (A := ℚ) X) := by
  classical
  refine ⟨fun _ => constClass_bijective, fun ⟨hinj,hs⟩ => ⟨?_,fun x y => ?_⟩⟩
  · by_contra hx
    exact zero_ne_one (hinj (value_ext fun x => (hx ⟨x⟩).elim))
  · by_contra h
    obtain ⟨a,ha⟩ := exists_value (fun z => if Joined x z then (1:ℚ) else 0)
      (fun z w p => if_congr ⟨fun h => h.trans p,fun h => h.trans p.symm⟩ rfl rfl)
    obtain ⟨r,rfl⟩ := hs a
    have h0 := ha y
    have h1 := ha x
    rw [ite_eq_right h, value_constClass] at h0
    rw [ite_eq_left (.refl _), value_constClass] at h1
    exact zero_ne_one (h0.symm.trans h1)

lemma pathConnectedSpace_iff_bijective (f : C(X,Y))
    (h : Function.Bijective (pullH ℚ f 0)) :
    PathConnectedSpace X ↔ PathConnectedSpace Y := by
  rw [pathConnectedSpace_iff_Hzero, pathConnectedSpace_iff_Hzero]
  rw [← h.of_comp_iff']
  rw [show (pullH ℚ f 0) ∘ (constClass Y) = constClass X from
    funext (pullH_constClass ℚ f)]


variable {D E : Type} [TopologicalSpace D] [TopologicalSpace E] (R : Type) [Ring R]

def cincl (t : I) : C(X, I × X) := (ContinuousMap.const _ t).prodMk (.id _)

lemma snd_qiso (i : ℤ) : Function.Bijective (pullH R (.snd : C(I × X,X)) i) := by
  change Function.Bijective ((pull R (.snd : C(I × X,X))).H i)
  refine pull_qiso_homotopy (cincl 0) ?_ (.refl _) i
  obtain ⟨f,hf,h0,h1,_⟩ := Collapses.iff_exists.mp (.interval 0)
  exact .symm ⟨⟨⟨fun z => (f (z.1,z.2.1), z.2.2), by fun_prop⟩,
    fun x => Prod.ext (h0 x.1) rfl, fun x => Prod.ext (h1 x.1) rfl⟩⟩

variable (u : C(D,X)) (v : C(E,Y))

def cyl : C(I × D, I × X) := ContinuousMap.fst.prodMk (u.comp .snd)

lemma rel_cincl (s t : I) (i : ℤ) :
    relPullH R u (cyl u) (cincl s) (cincl s) rfl i =
    relPullH R u (cyl u) (cincl t) (cincl t) rfl i := by
  let a := relPullH R (cyl u) u .snd .snd rfl i
  have e (z : I) :
      relPullH R u (cyl u) (cincl z) (cincl z) rfl i ∘ₗ a =
        LinearMap.id := by
    erw [relPullH_comp]
    exact relPullH_id ..
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := (show Function.Bijective a from
    relPullH_bijective _ _ _ _ _ _ (snd_qiso R) (snd_qiso R) _).2 x
  exact DFunLike.congr_fun ((e s).trans (e t).symm) y

/-- Invariants of a rational homology push and target space. -/
structure JacInv where
  ker : Submodule ℚ (Module.Dual ℚ (relCohom ℚ u 1))
  surjective : Prop
  pathConnected : Prop

def JacInv.make (a : relCohom ℚ v 1 →ₗ[ℚ] relCohom ℚ u 1) : JacInv u :=
  ⟨a.dualMap.ker, Function.Surjective a.dualMap, PathConnectedSpace Y⟩

lemma JacInv.make_eq {Z F : Type} [TopologicalSpace Z] [TopologicalSpace F]
    (t : C(F,Z)) (a : relCohom ℚ v 1 →ₗ[ℚ] relCohom ℚ u 1)
    (b : relCohom ℚ t 1 →ₗ[ℚ] relCohom ℚ u 1)
    (f : C(Y,Z)) (g : C(E,F)) (w : f.comp v = t.comp g)
    (hf : ∀ i, Function.Bijective (pullH ℚ f i))
    (hg : ∀ i, Function.Bijective (pullH ℚ g i))
    (e : a ∘ₗ relPullH ℚ v t f g w 1 = b) :
    JacInv.make u v a = JacInv.make u t b := by
  subst b
  have h : Function.Bijective (relPullH ℚ v t f g w 1).dualMap :=
    (LinearEquiv.ofBijective _ (relPullH_bijective _ _ _ _ _ _ hf hg 1)).dualMap.bijective
  unfold JacInv.make
  rw [show (a ∘ₗ relPullH ℚ v t f g w 1).dualMap =
    (relPullH ℚ v t f g w 1).dualMap ∘ₗ a.dualMap from rfl]
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr h.1)]
  rw [LinearMap.coe_comp, show Function.Surjective
    ((relPullH ℚ v t f g w 1).dualMap ∘ a.dualMap) ↔ Function.Surjective a.dualMap from
      ⟨fun hs x => (hs (_)).imp fun _ e => h.1 e, h.2.comp⟩]
  rw [pathConnectedSpace_iff_bijective f (hf 0)]

end OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.MixedTate.Based
open Betti

variable {S : Scheme.{0}} {D X : SchFT qbar} {Y : SFT S}
  {d : D ⟶ X} {p : SFT.base S ⟶ Y} {s : S.pt ℂ}






end OAI.NumberTheory.Transcendence.MixedTate.Based
