module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffBaseDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffSpace
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Eff.VectorSparse
public import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RegAPI

/-! # Effective semialgebraic geometry of schemes

Interface `AnSA`. See also
`MumfordTate.EffAG` (`AG` algorithms on schemes),
`EffScheme` (meaning of `esa` with values in complex points),
`EffBaseDefs` (`EBASE R s`: point `s : (Sp R).pt ℂ` with
`baseExact s` via `exactC` on ring elements; `baseFamily` for varying
base point), and `EffEnum`, `EffBasic`, `Eff.Tactic`
(semialgebraic algorithms; tactics `eff`, `esa_eff`).

Use with `[AnSA] [AG]`.

* `spaceData` of complex points. At a base point, or over a probe
  with `baseFamily`.
* Describe a map into points by equations on names, and conversely.
* Test membership in open sets, evaluate sections.
* Functoriality for `fullMapData`. In particular morphisms and products
  in `SchFT`.
* Base point families in coordinates or as points.
* Exact maps in from algebraic points.

`AnCore` and `AnSpace` are the basic nodes; `AnSA` bundles these with
`ESATheory`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Effective
open Geo AGFrame




/-- Total space over a probe, in the order used in `anProbe`. -/
abbrev AnProbe {R T : Type} [CommRing R] (X : SchFT R) (s : T → (Sp R).pt ℂ) :=
  {z : X.X.pt ℂ × T // X.π.pt z.1 = s z.2}





namespace AnSA

/-! ### Base points -/




@[effect] lemma sp_family :
    Can (ERING R, ECODE T, ALL σ : T → R →+* ℂ,
      (INPUT r, esa (fun t => σ t r)) ⟶ₑ baseFamily (fun t => Sp.pt (σ t))) := by
  eff_intro' R T σ r
  simp only [Sp.toRingHom_pt]
  eff


section


variable [ESABase]






/-- Type-specialized wrapper for points of the base object. -/
@[implicit_reducible] def asPt {R : Type} [CommRing R] (s : (Sp R).pt ℂ) :
    (base (Sp R)).X.pt ℂ := s





end

/-! ### Operations -/

variable [ESABase]









/-! ### Algebraic points -/






/-! ### Spaces -/




section



end
end AnSA

namespace AnSA

/-! ### The standard embeddings of ℚ and number fields -/




/-! ### Finding algebraic points -/

lemma exists_point [SA.QE] {R : Type} [CommRing R] {X : SchFT R} {s : (Sp R).pt qbar}
    (x : X.pt (s.map (algebraMap qbar ℂ))) (hx : SA.Const ∅ x) :
    ∃ y : X.pt s, y.map (algebraMap qbar ℂ) = x := by
  obtain ⟨y,hy⟩ := (SA.pt_const_iff x.val).mp hx.val
  have hp := x.property
  rw [← hy, Scheme.pt.pt_map] at hp
  have h := congrArg Scheme.pt.toRingHom hp
  rw [Sp.toRingHom_map, Sp.toRingHom_map] at h
  exact ⟨⟨y, Sp.ptEquiv.injective <| RingHom.ext fun r =>
    (algebraMap qbar ℂ).injective (DFunLike.congr_fun h r)⟩, Subtype.ext hy⟩


end AnSA

/-! ### Examples -/



end OAI.NumberTheory.Transcendence.Effective
