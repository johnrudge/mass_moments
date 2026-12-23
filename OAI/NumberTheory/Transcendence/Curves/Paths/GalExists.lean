module

public import OAI.NumberTheory.Transcendence.Curves.Paths.GalRel
public import OAI.NumberTheory.Transcendence.Curves.Algebra
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Existence of matched paths

Profinite path transport constraints into finite fibers are clopen.
By compactness, to find a profinite path satisfying a tensor-stable
family of constraints, it suffices to check that each pair of points
to match is joined. For curves (`CurveComponents`) this in turn can
be tested on geometric idempotents.

In particular we prove existence of Galois conjugate profinite paths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct Set Filter Topology

/-! ## Points on tensor products -/

namespace Sol

variable {R A B K K' : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing K] [CommRing K']
  [Algebra R A] [Algebra R B] {ι : R →+* K}

def tensorLift (a : Sol ι A) (b : Sol ι B) : Sol ι (A ⊗[R] B) :=
  letI := ι.toAlgebra
  equivAlgHom.symm (Algebra.TensorProduct.lift
    (equivAlgHom a) (equivAlgHom b) (fun _ _ => .all _ _))

@[simp] theorem tensorLift_tmul (a : Sol ι A) (b : Sol ι B) (x : A) (y : B) :
    tensorLift a b (x ⊗ₜ[R] y) = a x * b y := by
  let := ι.toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => .all _ _) _ _

@[simp] theorem tensorLift_comp_left (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeLeft = a := by
  ext x; simp

@[simp] theorem tensorLift_comp_right (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeRight = b := by
  ext x; simp

theorem tensor_ext {a b : Sol ι (A ⊗[R] B)}
    (hl : a.comp Algebra.TensorProduct.includeLeft = b.comp Algebra.TensorProduct.includeLeft)
    (hr : a.comp Algebra.TensorProduct.includeRight = b.comp Algebra.TensorProduct.includeRight) :
    a = b :=
  letI := ι.toAlgebra
  equivAlgHom.injective <| Algebra.TensorProduct.ext
    (congrArg equivAlgHom hl) (congrArg equivAlgHom hr)

theorem tensorLift_map_apply (σ : K →+* K') {ι' : R →+* K'}
    {a : Sol ι A} {b : Sol ι B}
    {a' : Sol ι' A} {b' : Sol ι' B}
    (ha : ∀ z, σ (a z) = a' z) (hb : ∀ z, σ (b z) = b' z)
    (z : A ⊗[R] B) : σ (a.tensorLift b z) = a'.tensorLift b' z := by
  induction z with
  | tmul x y => simp [ha, hb]
  | add u v hu hv => simp only [map_add, hu, hv]

end Sol

namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

namespace FinEt

instance [SmoothCurve k A] (B : FinEt k A) : SmoothCurve k B :=
  SmoothCurve.of_etale k A B

abbrev tensor (B D : FinEt k A) : FinEt k A where
  carrier := B ⊗[A] D
  etale := Algebra.Etale.comp A B _

theorem tr_tensorLift (B D : FinEt k A) (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber x) :
    (B.tensor D).tr p (u.tensorLift v) = (B.tr p u).tensorLift (D.tr p v) := by
  apply Sol.tensor_ext
  · rw [← tr_comp, Sol.tensorLift_comp_left, Sol.tensorLift_comp_left]
  · rw [← tr_comp, Sol.tensorLift_comp_right, Sol.tensorLift_comp_right]

theorem tr_tensorLift_eq_iff (B D : FinEt k A) (p : ProPath x y)
    (u : B.Fiber x) (v : D.Fiber x) (u' : B.Fiber y) (v' : D.Fiber y) :
    (B.tensor D).tr p (u.tensorLift v) = u'.tensorLift v' ↔
      B.tr p u = u' ∧ D.tr p v = v' := by
  rw [tr_tensorLift]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeLeft) h,
      by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeRight) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem exists_tr_iff (B : FinEt k A) (u : B.Fiber x) (v : B.Fiber y) :
    (∃ p, B.tr p u = v) ↔ Joined (B.point u) (B.point v) := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨q, _⟩ := (B.tr_eq_iff ..).mp h
    exact q.joined
  · intro h
    let q : ProPath (B.point u) (B.point v) := ⟨h, 1⟩
    exact ⟨(q.map (B.proj ι)).cast (B.proj_point u).symm (B.proj_point v).symm,
      (B.tr_eq_iff ..).mpr ⟨q, by
        erw [ProPath.cast_cast]
        rfl⟩⟩

end FinEt

/-- Existence of a profinite path satisfying any tensor-stable family of
constraints, once they are individually feasible. -/
theorem ProPath.exists_for_rel (hxy : Joined x y)
    (r : (B : FinEt k A) → B.Fiber x → B.Fiber y → Prop)
    (hj : ∀ B u v, r B u v → Joined (B.point u) (B.point v))
    (ht : ∀ B D u v w z, r B u v → r D w z → r (B.tensor D) (u.tensorLift w) (v.tensorLift z)) :
    ∃ p, ∀ B u v, r B u v → B.tr p u = v := by
  let I := (B : FinEt k A) × (u : B.Fiber x) × {v : B.Fiber y // r B u v}
  rcases isEmpty_or_nonempty I with h|h
  · exact ⟨⟨hxy, 1⟩, fun B u v h' => (h.false ⟨B, u, v, h'⟩).elim⟩
  let t (i : I) := {p | i.1.tr p i.2.1 = i.2.2.val}
  have hc i : IsClosed (t i) := ((i.1.lc _ _ _).isClopen_fiber _).isClosed
  have hn i : (t i).Nonempty := (i.1.exists_tr_iff ..).mpr (hj _ _ _ i.2.2.property)
  have hd : Directed (· ⊇ ·) t := by
    rintro ⟨B, u, v, hr⟩ ⟨D, w, z, hr'⟩
    refine ⟨⟨_, _, _, ht B D u v w z hr hr'⟩, fun p hp => ?_, fun p hp => ?_⟩
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).1
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).2
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd hn (fun i => (hc i).isCompact) hc
  exact ⟨p, fun B u v h => mem_iInter.mp hp ⟨B, u, v, h⟩⟩

/-! ## Testing components -/

theorem idempotent_eq_of_joined (h : Joined x y) (a : A) (ha : IsIdempotentElem a) :
    x a = y a := by
  let f (x : Sol ι A) : ({0, 1} : Set ℂ) :=
    ⟨x a, IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map x)⟩
  let p := h.somePath.map (f := f) ((Sol.continuous_apply _).subtype_mk _)
  exact congrArg Subtype.val ((isPreconnected_range p.continuous).subsingleton
    ⟨0, p.source⟩ ⟨1, p.target⟩)






abbrev FinEt.trivial (k A : Type) [Field k] [CommRing A] [Algebra k A] : FinEt k A where
  carrier := A


section
variable {L M D : Type} [Field L] [CommRing M] [Nontrivial M] [CommRing D]


private theorem tensor_match {B E : FinEt k A} {φ : A →+* D}
    {l : L →+* ℂ} {ρ : L →+* M} {s : D →+* M}
    (u : B.Fiber x) (v : E.Fiber x) (f : Sol φ B) (g : Sol φ E)
    (hf : ∀ b, ∃ z, u b = l z ∧ s (f b) = ρ z)
    (hg : ∀ b, ∃ z, v b = l z ∧ s (g b) = ρ z)
    (a : B ⊗[A] E) :
    ∃ z, u.tensorLift v a = l z ∧ s (f.tensorLift g a) = ρ z := by
  induction a with
  | add _ _ h₁ h₂ =>
    obtain ⟨z, h, h'⟩ := h₁
    obtain ⟨w, e, e'⟩ := h₂
    exact ⟨z+w, by simp [h, e, h', e']⟩
  | tmul b c =>
    obtain ⟨z, h, h'⟩ := hf b
    obtain ⟨w, e, e'⟩ := hg c
    exact ⟨z*w, by simp [h, e, h', e']⟩


end

end Curves
end OAI.NumberTheory.Transcendence
