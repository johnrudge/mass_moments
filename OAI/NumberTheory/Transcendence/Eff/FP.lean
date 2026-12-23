module

public import OAI.NumberTheory.Transcendence.Eff.Vector
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Working with finitely presented modules

Over an enumerable commutative ring, we use the following invariant of
finitely presented modules (`FP.data`).

* r.e. module: elements enumerable, operations effective, equality
  semidecidable.
* Supply finite generators.
* Mapping property: given any r.e. target module, we can enumerate
  all linear maps to it.

This holds for finite free modules. It passes to (split) retracts and
to quotients by finitely generated submodules (giving generators).

Powerful consequence: to compute a normal form known to exist, we
can search for it from a family of models with the same invariant,
by semideciding invertibility of a pair of maps.

Over a PID, we also show the invariant passes to kernels between finite
free modules: certify a retraction onto the kernel by expressions
using the original linear map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.FP
open Module

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [ERep R] [ERep M]

scoped macro "RM " R:term:max Ms:(ppSpace ident)+ ", " t:term : term =>
  Ms.foldrM (init := t) fun M t =>
    `(ALL ($M:ident : Type) [AddCommGroup $M] [Module $R $M] [ERep $M], $t)

def re : ETask :=
  moduleOps R M ∧ₑ semiEqE M ∧ₑ enumerate M

def data : ETask :=
  re R M ∧ₑ getE (⊤ : Submodule R M) ∧ₑ
    RM R N, re R N ⟶ₑ enumerate (M →ₗ[R] N)

scoped macro "PM " R:term:max Ms:(ppSpace ident)+ ", " t:term : term =>
  Ms.foldrM (init := t) fun M t => `(RM $R $M, data $R $M ⟶ₑ $t)

local macro "BASE " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R], enumRing $R ⟶ₑ $t)

lemma finite (h : Can (data R M)) : Module.Finite R M := by
  have : Can (getE (⊤ : Submodule R M)) := by eff
  obtain ⟨l,hl,-⟩ := can_eFind_iff.mp this
  exact ⟨hl ▸ Submodule.fg_span (List.finite_toSet l)⟩




@[scoped effect] lemma semi_le_ker :
    Can (ALL (R : Type) [CommRing R], RM R M N,
      getE (0 : N) ⟶ₑ semiEqE N ⟶ₑ
      INPUT (p : Submodule R M) (f : M →ₗ[R] N), semi (p ≤ LinearMap.ker f)) := by
  eff_intro' R M N (p,h) f
  eff_obtain l hl := h
  rw [← hl, Submodule.span_le]
  eff_change semi (∀ x ∈ l, f x = 0)
  eff


@[scoped effect 1100] lemma linear_semi_eq :
    Can (ALL (R : Type*) [CommRing R],
      ALL (M : Type*) (N : Type*) [AddCommGroup M] [AddCommGroup N]
        [Module R M] [Module R N] [ERep M] [ERep N],
      getE (⊤ : Submodule R M) ⟶ₑ semiEqE N ⟶ₑ semiEqE (M →ₗ[R] N)) := by
  eff_intro' R M N +h f g
  eff_obtain l hl := h
  have e : f = g ↔ ∀ x ∈ l, f x = g x := by
    exact ⟨by rintro rfl; simp, LinearMap.ext_on hl⟩
  rw [e]
  eff

lemma equiv_enum :
    Can (ALL (R : Type) [CommRing R] [ERep R], PM R M N,
      enumerate (M ≃ₗ[R] N)) := by eff

/-- If an enumerable family of models contains a module isomorphic to M,
find such a model and an effective isomorphism. -/
lemma search :
    Can (ALL (R : Type) [CommRing R] [ERep R], PM R M,
      ALL (ι : Type*) [ERep ι] (N : ι → Type)
        [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, ERep (N i)]
        (_ : ∃ i, Nonempty (N i ≃ₗ[R] M)),
      enumerate ι ⟶ₑ (INPUT i, data R (N i)) ⟶ₑ
      SOME p : (Σ i, N i ≃ₗ[R] M), getE p) := by
  eff_intro' R M ι N h +_ +_
  eff_apply can_element
  · obtain ⟨i,⟨u⟩⟩ := h
    exact ⟨⟨i,u⟩⟩
  · eff [equiv_enum]

/-! ## Kernels with torsion-free source and free target -/

section

variable {R M} [IsDomain R] [IsPrincipalIdealRing R]
  {N : Type} [AddCommGroup N] [Module R N] [Free R N] [Module.Finite R N]
omit [ERep R] [ERep M]

/-- Extend through a submodule inclusion up to nonzero scalar. -/
private lemma extend (L : Submodule R N) (g : L →ₗ[R] M) :
    ∃ (r : R) (h : N →ₗ[R] M), r ≠ 0 ∧ h.comp L.subtype = r • g := by
  obtain ⟨n,s⟩ := Submodule.smithNormalForm (finBasis R N) L
  let v (i) := (∏ j ∈ Finset.univ.erase i, s.a j) • g (s.bN i)
  refine ⟨∏ i, s.a i, s.bM.constr R (Function.extend s.f v 0), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _ e
    apply s.bN.ne_zero i
    exact Subtype.ext (by simp [s.snf, e])
  · apply s.bN.ext
    intro i
    rw [LinearMap.comp_apply, Submodule.coe_subtype, s.snf, map_smul,
      Basis.constr_basis, s.f.injective.extend_apply]
    dsimp only [v]
    rw [smul_smul, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    rfl

/-- Certificate of a projection onto the kernel. The `h`-identity
certifies that the projection acts as identity on the kernel (when M
is torsion free). -/
private lemma projection (f : M →ₗ[R] N) :
    ∃ d : (M →ₗ[R] M) × R × (N →ₗ[R] M),
      f.comp d.1 = 0 ∧ d.2.1 ≠ 0 ∧
      d.2.2.comp f = d.2.1 • (LinearMap.id - d.1) := by
  obtain ⟨g,eg⟩ := projective_lifting_property f.rangeRestrict LinearMap.id
    (by rintro ⟨y, x, rfl⟩; exact ⟨x,rfl⟩)
  obtain ⟨r,h,hr,e⟩ := extend (LinearMap.range f) g
  refine ⟨⟨LinearMap.id - g.comp f.rangeRestrict, r, h⟩, ?_, hr, ?_⟩
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
      map_sub, LinearMap.zero_apply, sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun eg (f.rangeRestrict x)).symm
  · dsimp only
    rw [sub_sub_cancel]
    exact LinearMap.ext fun x => DFunLike.congr_fun e (f.rangeRestrict x)

end


end OAI.NumberTheory.Transcendence.Effective.FP
