module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import OAI.NumberTheory.Transcendence.Curves.DG.Cone
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Face
public import OAI.NumberTheory.Transcendence.Geo.Betti.Times
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import OAI.NumberTheory.Transcendence.Curves.Paths.ProBetti
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Curves.Paths.VanishSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalExists
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ModTrans
import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof

/-!
# Trivializing finite cohomology classes on the path Cell

On powers of a smooth affine curve, we can trivialize positive-degree
finite coefficient classes by finite covers. Thus degree zero classes of
the path Cell become constant (that is, lie in the image from length 0).

Everything here is by pullback. A single cover of the curve works for
all degree zero classes and endpoint lifts, simplifying iteration.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Module Matrix

namespace OAI.NumberTheory.Transcendence.Curves
open Cell

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

namespace FinEt

@[implicit_reducible] def compose (B : FinEt k A) (D : FinEt k B) : FinEt k A :=
  letI := ((algebraMap B D).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  { carrier := D
    tower := IsScalarTower.of_algebraMap_eq fun x =>
      (IsScalarTower.algebraMap_apply k B D x).trans
        (congrArg (algebraMap B D) (IsScalarTower.algebraMap_apply k A B x))
    finite := .trans B _
    etale := .comp A B D }

lemma compose_proj (s : k →+* ℂ) (B : FinEt k A) (D : FinEt k B) (x) :
    (B.compose D).proj s x = B.proj s (D.proj s x) := rfl

variable [SmoothCurve k A] (B : FinEt k A)

def affProj : SFT.aff k B ⟶ SFT.aff k A :=
  SFT.affMap (IsScalarTower.toAlgHom k A B)

lemma affProj_affPt (s : k →+* ℂ) (x : Sol s B) :
    B.affProj.pt x.affPt = (B.proj s x).affPt :=
  (x.affPt_comp _).symm


lemma compose_affProj (D : FinEt k B) :
    (B.compose D).affProj = D.affProj ≫ B.affProj :=
  SFT.affMap_comp (IsScalarTower.toAlgHom k B D) (IsScalarTower.toAlgHom k A B)

end FinEt

/-- First finite-cover input: killing H¹ in a single cover. -/
class CurveKillOne : Prop where
  kill {k : Type} [Field k] [IsAlgClosed k] (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A] (p : ℕ) [Fact p.Prime] :
    ∃ B : FinEt k A, Function.Surjective (B.proj s) ∧
      ∀ z, pullB (Sp.pt s) (ZMod p) 1 (singleMap B.affProj) z = 0

namespace Cobar.Raw
open Functor.LaxMonoidal

section

variable {S : Scheme.{0}} {X Y X' Y' : Cell (SFT S)} {U U' V V' : SFT S}

def Kills (s : S.pt ℂ) (R : Type) [Ring R] (f : X ⟶ X') : Prop :=
  ∀ (i : ℤ), 0 < i → ∀ z, pullB s R i f z = 0

variable {s : S.pt ℂ} {F : Type} [Field F] [KunB]

lemma Kills.tensor {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : Kills s F f) (hg : Kills s F g) :
    Kills s F (f ⊗ₘ g) := by
  intro i hi z
  induction z using crossB_induction with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, ha, hb, zero_add]
  | cross a b e x y =>
    rw [pullS_crossS]
    rcases show 0 < a ∨ 0 < b by omega with ha | hb
    · rw [hf a ha x, map_zero]; rfl
    · rw [hg b hb y, map_zero]

lemma Kills.prod {f : U ⟶ U'} {g : V ⟶ V'} (hf : Kills s F (singleMap f))
    (hg : Kills s F (singleMap g)) : Kills s F (singleMap (f ⊗ₘ g)) := by
  intro i hi z
  change pullS (SFT.anFunctor s) F i ((singleFunctor _).map (f ⊗ₘ g)) z = 0
  apply (pullS_bijective_of_isIso (SFT.anFunctor s) F i (μ (singleFunctor _) U V)).1
  rw [map_zero, ← pullS_comp_apply, ← μ_natural, pullS_comp_apply]
  exact hf.tensor hg i hi _


end

section Coefficient

open Function

lemma exists_zmod_ses (a b : ℕ) [NeZero b] :
    ∃ (f : ZMod a →+ ZMod (b*a)) (g : ZMod (b*a) →+ ZMod b),
      Injective f ∧ Function.Exact f g ∧ Surjective g := by
  let h : ℤ →+ ZMod (b*a) :=
    { toFun := fun i => (↑((b : ℤ) * i))
      map_zero' := by simp
      map_add' := by simp [mul_add] }
  have hh : h a = 0 := by
    change (↑((b : ℤ) * a) : ZMod (b*a)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
  let f := ZMod.lift a ⟨h, hh⟩
  let g := ZMod.castHom (dvd_mul_right b a) (ZMod b)
  have hf (i : ℤ) : f i = ↑((b : ℤ) * i) := ZMod.lift_coe a ⟨h, hh⟩ i
  refine ⟨f, g.toAddMonoidHom, ?_, ?_, ZMod.castHom_surjective (dvd_mul_right b a)⟩
  · rw [injective_iff_map_eq_zero f]
    rintro z
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
    rw [hf, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_mul, mul_dvd_mul_iff_left (show (b : ℤ) ≠ 0 from NeZero.ne _)]
    exact id
  · change Function.Exact f g
    intro y
    constructor
    · obtain ⟨i, rfl⟩ := ZMod.intCast_surjective y
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rintro ⟨j, rfl⟩
      exact ⟨_, hf j⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
      rw [hf, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_right _ _

lemma Kills.composite {S : Scheme.{0}} {s : S.pt ℂ} {X Y Z : Cell (SFT S)}
    {a b : ℕ} [NeZero b] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Kills s (ZMod a) f) (hg : Kills s (ZMod b) g) :
    Kills s (ZMod (b*a)) (f ≫ g) := by
  obtain ⟨l, r, hl, e, hr⟩ := exists_zmod_ses a b
  intro i hi z
  let F := SFT.anFunctor s
  have mid : Function.Exact (Y.postS F i l) (Y.postS F i r) :=
    (Y.shortExact_postCS F hl e hr).les.mid i
  obtain ⟨y, hy⟩ := (mid (pullB s _ i g z)).mp (by rw [postS_pullS, hg i hi])
  rw [pullS_comp_apply, ←hy, ← postS_pullS, hf i hi, map_zero]

end Coefficient


/-! ## From layers to paths -/

section Layer

variable {S : Scheme.{0}} {s : S.pt ℂ} {R : Type} [Ring R] {n : ℕ}
variable {U V W : SFT S}
variable {x y : 𝟙_ (SFT S) ⟶ U} {x' y' : 𝟙_ (SFT S) ⟶ V}







end Layer


end Cobar.Raw

open Filter Topology

namespace FinEt

variable {s : k →+* ℂ}

lemma lift_path (B : FinEt k A) {x y : Sol s A} (g : Path x y)
    (u : B.Fiber x) (v : B.Fiber y)
    (h : B.tr (.of (.mk g)) u = v) :
    ∃ q : Path (B.point u) (B.point v), ∀ r, B.proj s (q r) = g r := by
  rw [tr, PathAction.proAct_of] at h
  have e := (B.fiberIso s).symm.commutes (.mk g) u
  rw [h, Covering.act] at e
  have c := (B.proj_finCovering s).covering
  have r := g.source.trans (B.proj_point u).symm
  exact ⟨⟨c.liftPath g.toContinuousMap (B.point u) r, c.liftPath_zero _ _ r,
    congrArg Subtype.val e⟩, congrFun (c.liftPath_lifts _ _ r)⟩

lemma descends_point {D : Type} [CommRing D] [Algebra qbar D] (B : FinEt qbar D)
    {x : Sol (.id qbar) D} (u : B.Fiber (x.extend (algebraMap qbar ℂ))) :
    ∃ z : Sol (.id qbar) B, z.restrict D = x ∧ ∀ a, (z a : ℂ) = u a := by
  have hu : u.Algebraic := B.algebraic (fun d => (x d).property) u
  refine ⟨⟨(B.point u).toRingHom.codRestrict qbar hu, ?_⟩, ?_, fun _ => rfl⟩
  · intro a; exact Subtype.ext ((B.point u).commutes a)
  · exact Sol.ext fun d => Subtype.ext (u.commutes d)

end FinEt

namespace Cobar.Raw
open OAI.NumberTheory.Transcendence.MumfordTate



local notation "iQ" => algebraMap qbar ℂ

section
variable [KunB] [CurveVanish] [CurveKillOne] [ArtinKit]


end

/-! ## Base change -/

open scoped TensorProduct

namespace Base

variable [Algebra k qbar]

local notation "L" => algebraMap k qbar
local notation "A'" => qbar ⊗[k] A

def lift (x : Sol (.id k) A) : Sol (.id qbar) A' :=
  Sol.extendTensor (x.extend ((RingHom.id qbar).comp L))

lemma lift_right (x : Sol (.id k) A) (a) :
    lift x (1 ⊗ₜ[k] a) = L (x a) := by simp [lift]


variable {t : qbar →+* ℂ} {x y : Sol (.id k) A}

abbrev e : Sol t A' ≃ₜ Sol (t.comp L) A := Sol.tensorHomeomorph

lemma lift_down (x : Sol (.id k) A) :
    x.extend (t.comp L) = e ((lift x).extend t) :=
  Sol.ext fun a => (congrArg t (lift_right x a)).symm

lemma lift_up (x : Sol (.id k) A) :
    (lift x).extend t = e.symm (x.extend (t.comp L)) := by
  rw [lift_down x, Homeomorph.symm_apply_apply]

abbrev f : C(Sol t A', Sol (t.comp L) A) := ⟨e, e.continuous⟩
abbrev g : C(Sol (t.comp L) A, Sol t A') := ⟨e.symm, e.symm.continuous⟩

def down (p : ProPath ((lift x).extend t) ((lift y).extend t)) :
    ProPath (x.extend (t.comp L)) (y.extend (t.comp L)) :=
  (p.map f).cast (lift_down x) (lift_down y)

def up (p : ProPath (x.extend (t.comp L)) (y.extend (t.comp L))) :
    ProPath ((lift x).extend t) ((lift y).extend t) :=
  (p.map g).cast (lift_up x) (lift_up y)

lemma up_down (p : ProPath ((lift x).extend t) ((lift y).extend t)) : up (down p) = p := by
  erw [up, down, ProPath.map_cast,
    ProPath.map_leftInverse (f := f (t := t) (A := A)) (g := g) e.left_inv,
    ProPath.cast_cast, ProPath.cast_cast, ProPath.cast_rfl]

lemma down_up (p : ProPath (x.extend (t.comp L)) (y.extend (t.comp L))) : down (up p) = p := by
  erw [down, up, ProPath.map_cast,
    ProPath.map_leftInverse (f := g (t := t) (A := A) (k := k)) (g := f) e.right_inv,
    ProPath.cast_cast, ProPath.cast_cast, ProPath.cast_rfl]

variable [SmoothCurve k A] {n : ℕ}


lemma pt : (Sp.map L).pt (Sp.pt t) = Sp.pt (t.comp L) := by simp


variable [KunB] [CurveVanish] [CurveKillOne] [ArtinKit] [ProGalois]


end Base


end Cobar.Raw
end OAI.NumberTheory.Transcendence.Curves
