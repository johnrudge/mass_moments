module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Setup
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.EffPunch
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.API
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-! # Effective quantification of the diagram data in a certificate -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Effective
open Cube

section

variable {I J : Type} [SmallCategory I] [SmallCategory J]

class Display (F : Frame I) where
  u (i) : AGFrame (F.U.obj i)
  b (i) : AGFrame (F.B.obj i)
  m (i) : AGFrame (F.M.obj i)

attribute [implicit_reducible, instance] Display.u Display.b Display.m

instance (F : Frame I) [Display F] (t : J ⥤ I) : Display (F.pre t) where
  u i := Display.u (F := F) (t.obj i)
  b i := Display.b (F := F) (t.obj i)
  m i := Display.m (F := F) (t.obj i)

instance (U B M j m a o sn) [h : ∀ i, AGFrame (Functor.obj U i)]
    [k : ∀ i, AGFrame (Functor.obj B i)] [l : ∀ i, AGFrame (Functor.obj M i)] :
    Display (@Frame.mk I _ U B M j m a o sn) := ⟨h,k,l⟩


end

scoped macro "ECFRAME " I:term:max ppSpace F:ident ", " t:term : term =>
  `(ALL ($F:ident : Frame $I) [Display $F], frameData $F ⟶ₑ $t)







private lemma covers_test {S : Scheme.{0}} {ι : Type} (X : Cube ι ⥤ SFT S) :
    Covers X ↔
      (∀ a, IsOpenImmersion (X.map (stop a)).hom) ∧
      (∀ a, Set.range (X.map (stop a)).hom = ⋂ i : ↥(a.unop), Set.range (leg X i.val).hom) ∧
      (⋃ i, Set.range (leg X i).hom) = Set.univ := by
  simp [Covers, Set.ext_iff, Subtype.forall]


private lemma label_test {U B : SchFT ℚ} (j : U ⟶ B) :
    Nonempty (Labels j) ↔
      ∃ (n : ℕ) (D : Fin n → B.X.IdealSheafData), B.π.SNC D ∧
        Set.range j.hom = ⋂ i, (↑(D i).support : Set B.X)ᶜ := by
  simp only [Set.ext_iff, Set.mem_iInter, Set.mem_compl_iff]
  exact ⟨fun ⟨l⟩ => ⟨_,_,l.snc,l.range⟩, fun ⟨_,_,h,k⟩ => ⟨⟨_,_,h,k⟩⟩⟩




private lemma cech_test {J : Type} [SmallCategory J] {ι : Type}
    (F : Frame (J × Cube ι)) :
    F.Cech ↔
      F.center.projective ∧ (∀ j, Covers (vertex F.M j)) ∧
      (∀ j, Covers (vertex F.B j)) ∧ (∀ j, Covers (vertex F.U j)) ∧
      (∀ j a, IsPullback (F.j.app (j,a)).hom
        (F.U.map (Prod.mkHom (𝟙 j) (stop a))).hom
        (F.B.map (Prod.mkHom (𝟙 j) (stop a))).hom
        (F.j.app (j,empty)).hom) :=
  ⟨fun h => ⟨h.projective,h.M,h.B,h.U,h.restrict⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩



lemma dim_test {R : Type} [CommRing R] (X : SchFT R) [Smooth X.π] (L : ℕ) :
    (∀ x, X.π.rdim x < L) ↔
      ∃ U : Fin L → X.X.Opens,
        (⨆ i, U i) = ⊤ ∧ ∀ i, SmoothDim ((U i).ι ≫ X.π) i := by
  have e (V : X.X.Opens) (z) :
      (V.ι ≫ X.π).rdim z = X.π.rdim z.val := by
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
    rfl
  constructor
  · intro h
    refine ⟨fun i => ⟨{x | X.π.rdim x = i.val}, X.π.isLocallyConstant_rdim {i.val}⟩,
      top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨_,h x⟩,rfl⟩),
      fun i => ⟨inferInstance, fun z => (e _ z).trans z.prop⟩⟩
  · rintro ⟨U,cov,h⟩ x
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ ⨆ i, U i from cov.symm ▸ trivial)
    change X.π.rdim (Subtype.val (p := (· ∈ U i)) ⟨x,hi⟩) < L
    exact lt_of_eq_of_lt ((e _ ⟨x,hi⟩).symm.trans ((h i).2 _)) i.isLt



end OAI.NumberTheory.Transcendence.IntegralSearch
