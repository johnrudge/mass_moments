module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.NcfAPI
public import OAI.NumberTheory.Transcendence.Eff.Polynomial
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Basic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic

/-! # Searching for measuring lines

Combine the geometry algorithms to search over measuring lines,
including testing all chart and divisor conditions.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.NcfProof

open MumfordTate.M Polynomial

scoped macro "LAB " i:ident ", " t:term : term =>
  `(ALL ($i:ident : Type) [Fintype $i] [ERep $i], finData $i ⟶ₑ $t)

/-! ## Some geometric tests -/

variable {J ι R : Type} [SmallCategory J] [Fintype ι] [CommRing R]

section




end

/-! ## Measuring charts -/

lemma lc_iff (p : R[X]) :
    IsUnit p.leadingCoeff ↔ ∃ n, p.natDegree ≤ n ∧ IsUnit (p.coeff n) := by
  refine ⟨fun h => ⟨_, le_rfl, h⟩, ?_⟩
  rintro ⟨n, le, u⟩
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim (p.coeff n) p.leadingCoeff ▸ u
  · obtain rfl := natDegree_eq_of_le_of_coeff_ne_zero le u.ne_zero
    exact u

lemma spIdeal_eq (I : Ideal R) :
    Sp.ideal I = Scheme.IdealSheafData.ofIdealTop (I.map Sp.global.toRingHom) := by
  rw [Sp.ideal_eq]
  apply congrArg
  exact Ideal.comap_symm Sp.global


def idealA1 (I : Ideal R[X]) : (A1 R).X.IdealSheafData := Sp.ideal I


def IsChart {S : SchFT R} (D : S.X.IdealSheafData) (p : R[X]) (f : A1 R ⟶ S) : Prop :=
  IsOpenImmersion f.hom ∧ D.comap f.hom = idealA1 (Ideal.span {p}) ∧
  p.coeff 0 = 0 ∧ p.coeff 1 = 1 ∧ p.Separable ∧ IsUnit p.leadingCoeff


/-- Candidate chart. -/
abbrev Ch (S : SchFT R) (D : S.X.IdealSheafData) :=
  {c : R[X] × (A1 R ⟶ S) // IsChart D c.1 c.2}

def Ch.toChart {S : SchFT R} {D : S.X.IdealSheafData} (c : Ch S D) :
    MeasuringChart S.π D :=
  ⟨c.1.2.hom, c.1.1, c.1.2.over, c.2.1, c.2.2.1,
   c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2⟩

def Ch.ofChart (L : LineGeometry R) (c : MeasuringChart L.s L.D) : Ch L.curve L.D :=
  ⟨⟨c.d, L.chartHom c⟩,
    c.openImm, c.divisor, c.coeff_zero, c.coeff_one, c.sep, c.leading⟩


/-! ## The inversion relation -/

section
variable {S : SchFT R} {A : Type} [CommRing A] {s : (Sp R).pt A}

lemma eval_point (x : (A1 R).pt s) :
    x.val.hom = Sp.map (eval₂RingHom s.toRingHom (A1.ptEquiv s x)) := by
  let f := x.val.toRingHom
  have e : f.comp C = s.toRingHom := Sp.ptEquiv.symm.injective (by
    change Sp.pt _ = Sp.pt _
    rw [Sp.pt_toRingHom]
    exact (Sp.map_pt _ _).symm.trans x.property)
  have h : eval₂RingHom s.toRingHom (A1.ptEquiv s x) = f := by
    ext
    · rw [e, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
    · rw [coe_eval₂RingHom, eval₂_X]
      exact x.val.evalΓ_global _
  rw [h]
  exact congrArg Scheme.pt.hom (Sp.pt_toRingHom x.val).symm

def exitMap (u : (Γ((Gm R).X, ⊤))ˣ) (f : A1 R ⟶ S) : Gm R ⟶ S :=
  A1.ofCoord u.val ≫ f

lemma exit_point (u : (Γ((Gm R).X, ⊤))ˣ) (f : A1 R ⟶ S) (x : (Gm R).pt s) :
    ((exitMap u f).pt x).val.hom =
    Sp.map (eval₂RingHom s.toRingHom (x.val.evalUnit u)) ≫ f.hom := by
  rw [exitMap, pt_comp]
  change ((A1.ofCoord u.val).pt x).val.hom ≫ _ = _
  rw [eval_point, A1.ptEquiv_ofCoord_pt]
  rfl


def Transition (f g : A1 R ⟶ S) : Prop :=
  ∀ {A : Type} [CommRing A] (h : R →+* A) (t : Aˣ),
    Sp.map (eval₂RingHom h t) ≫ f.hom = Sp.map (eval₂RingHom h ↑(t⁻¹)) ≫ g.hom

lemma transition_iff (f g : A1 R ⟶ S) :
    Transition f g ↔ exitMap (Gm.coord R) f = exitMap (Gm.coord R)⁻¹ g := by
  constructor
  · intro h
    apply Hom.ext_pt
    intro A _ s x
    apply Subtype.ext
    apply Scheme.pt.ext
    rw [exit_point, exit_point, map_inv]
    exact h _ _
  · intro e A _ h t
    let x := (Gm.ptEquiv (Sp.pt h)).symm t
    have : x.val.evalUnit (Gm.coord R) = t := (Gm.ptEquiv _).apply_symm_apply t
    have k := congrArg (fun f : Gm R ⟶ S => (f.pt x).val.hom) e
    rw [exit_point, exit_point, map_inv, this, Sp.toRingHom_pt] at k
    exact k
end


/-! ## Line geometry -/

structure Line (R : Type) [CommRing R] where
  obj : LineGeometry R
  [frame : AGFrame obj.curve]

attribute [instance] Line.frame



abbrev LineCode (R : Type) [CommRing R] :=
  Σ S : DSch R, Σ D : S.obj.X.IdealSheafData,
  {p : Ch S.obj D × Ch S.obj D //
    IsProjective S.obj.π ∧ NcfBase S.obj.π D ∧ Transition p.1.1.2 p.2.1.2}

def lineOf (c : LineCode R) : Line R where
  obj := ⟨_, c.1.obj.π, c.2.1, c.2.2.1.1.toChart, c.2.2.1.2.toChart, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩
  frame := c.1.frame


/-! ## Vertices

For clean reconstruction of the relative diagram we enumerate
schemes over another given scheme. The total space then has
structure map definitionally correct.
-/

structure Vertex (S : SchFT R) where
  rel : SFT S.X
  frame : AGFrame (rel.post S.π)

namespace Vertex

variable {S : SchFT R}

@[implicit_reducible] def space (v : Vertex S) : SchFT R := v.rel.post S.π

instance (v : Vertex S) : AGFrame v.space := v.frame

def proj (v : Vertex S) : v.space ⟶ S := ⟨v.rel.π, rfl⟩

def absolute (v : Vertex S) : Σ X : DSch R, X.obj ⟶ S :=
  ⟨display v.space, v.proj⟩

lemma surjective_absolute : Function.Surjective (absolute (S := S)) := by
  rintro ⟨@⟨@⟨X, π, hπ⟩, fr⟩, f, h⟩
  change X ⟶ S.X at f
  change f ≫ S.π = π at h
  subst π
  exact ⟨⟨{ X := X, π := f, sft := IsSFT.of_comp _ S.π }, fr⟩, rfl⟩




end Vertex


/-! ## Diagram code -/

section
variable (L : Line R) (v : J → Vertex L.obj.curve)
  (maps : ∀ j k, (j ⟶ k) → ((v j).space ⟶ (v k).space))
  (m : ι → ℕ)
  (V : ∀ j, ι → (v j).space.X.IdealSheafData)

def Valid : Prop :=
  let D : L.obj.curve.X.IdealSheafData := L.obj.D
  NcfShape L.obj.curve.π D m ∧
  (∀ j, Ncf L.obj.curve.π D m (v j).proj.hom (V j)) ∧
  (∀ j, IsProjective (v j).proj.hom) ∧
  (∀ j k f i, (V k i).comap (maps j k f).hom = V j i) ∧
  (∀ j k f, maps j k f ≫ (v k).proj = (v j).proj) ∧
  (∀ j, maps j j (𝟙 j) = 𝟙 _) ∧
  (∀ i j k f g, maps i k (f ≫ g) = maps i j f ≫ maps j k g)

variable {L v maps m V}

lemma Valid.over (h : Valid L v maps m V) {j k : J} (f : j ⟶ k) :
    (maps j k f).hom ≫ (v k).rel.π = (v j).rel.π :=
  congrArg Hom.hom (h.2.2.2.2.1 j k f)

def Valid.rel (h : Valid L v maps m V) : J ⥤ SFT L.obj.S where
  obj j := (v j).rel
  map f := ⟨(maps _ _ f).hom, h.over f⟩
  map_id j := by
    have e := congrArg Hom.hom (h.2.2.2.2.2.1 j)
    exact Hom.ext e
  map_comp f g := by
    have e := congrArg Hom.hom (h.2.2.2.2.2.2 _ _ _ f g)
    exact Hom.ext e

def Valid.line (h : Valid L v maps m V) : DNcfLine J ι R where
  obj := ⟨L.obj, h.rel, m, V, h.1, h.2.1, h.2.2.1, h.2.2.2.1 _ _⟩
  frame := { curve := L.frame, total := fun j => (v j).frame }

end




end OAI.NumberTheory.Transcendence.Effective.NcfProof
