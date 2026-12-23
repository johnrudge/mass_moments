module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RegAPI
public import OAI.NumberTheory.Transcendence.Geo.Along.Diag

/-! # Specifications: affine geometry

* `EqnsAPI` for equations `Eqns R ι`, quotient ring `E.Ring`, affine
  presentations `AP R`.
* `ViewAPI`: given a finite presentation (`v : RingView φ`) of
  `φ : R →+* S`, work with `v.spec` (Spec S as an R-scheme),
  `v.post X` (S-scheme viewed over R). Need data of R, S, φ as well
  (`getE v` is just data of generators and relations).
  * The scheme `v.spec` provides a convenient way of working directly
    with some explicit type S (a quotient ring, localization, etc.).
    The API includes effectiveness of passing between elements
    of S and global sections (`v.global`), and taking Spec of
    morphisms of rings.
  * Useful examples: `RingView.poly R`, `RingView.away x`.
  * When working with `RingView.postFunctor` it may be useful to
    use `attribute [local implicit_reducible] RingView.postFunctor`.
* `AffineAPI`: e.g. semidecide affineness, present an affine
  scheme explicitly, find an affine atlas.

Also an `eff` rule for `SFT.liftBC` (from mapData).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Lifting to a base change -/




/-! ## Equations -/

class EqnsAPI : Prop where
  eqns : Can (ERING R, EFIN ι,
    enumerate (Eqns R ι) ∧ₑ semiEqE (Eqns R ι))
  ring : Can (ERING R, EFIN ι, INPUT E : Eqns R ι,
    getE E.ideal ∧ₑ enumRing E.Ring ∧ₑ
    getE E.quot ∧ₑ getE E.base ∧ₑ getE E.gen)
  solves : Can (ERING R, ALL (A : Type) [CommRing A] [ERep A], enumRing A ⟶ₑ
    EFIN ι, INPUT (E : Eqns R ι) (ρ : R →+* A) (a : ι → A),
      (semi (E.Solves ρ a) ∧ₑ ALL h, getE (E.lift ρ a h)))
  ap : Can (ERING R, enumerate (AP R) ∧ₑ semiEqE (AP R))

namespace EqnsAPI
attribute [effect] eqns ring solves ap
end EqnsAPI

namespace EqnsEff

local macro "RING " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R], $t)

@[effect] lemma mk :
    Can (RING R, ALL (ι : Type) [ERep ι],
      INPUT L, getE (Eqns.mk L : Eqns R ι)) := by
  eff_intro _ _ _ _ _ (L, h)
  eff_apply h

@[effect] lemma rels :
    Can (RING R, ALL (ι : Type) [ERep ι],
      INPUT E : Eqns R ι, getE E.rels) := by
  eff_intro _ _ _ _ _ (E, h)
  eff_apply h

@[effect] lemma ap_mk :
    Can (RING R, INPUT (n : ℕ) (E : Eqns R (Fin n)), getE (AP.mk n E)) := by
  eff_intro _ _ _ (n, hn) (E, h)
  eff_split
  · eff_apply hn
  · eff_apply h

@[effect] lemma ap :
    Can (RING R, INPUT P : AP R, getE P.n ∧ₑ getE P.eqns) := by
  eff_intro _ _ _ (P, h)
  eff_apply h



end EqnsEff

/-! ## More typed wrappers -/

section
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]

namespace RingView
variable {φ : R →+* S}




end RingView

@[implicit_reducible]
def AP.global (P : AP R) : P.eqns.Ring ≃+* Γ(P.obj.X, ⊤) := Sp.global

end

local macro "VIEW " R:ident ppSpace S:ident ppSpace φ:ident ppSpace v:ident ", " t:term : term =>
  `(ERING $R $S, INPUT ($φ:ident : $R →+* $S) ($v:ident : RingView $φ), $t)


namespace ViewAPI
end ViewAPI




namespace AffineAPI
-- view/viewMap are for eff_obtain. ofAppTop is for eff_apply.
end AffineAPI

-- Useful when working with the spectrum of Γ(X, ⊤).
scoped instance (priority := low) noetherian_gamma (X : Scheme.{0}) [IsAffine X]
    [IsLocallyNoetherian X] : IsNoetherianRing Γ(X, ⊤) :=
  IsLocallyNoetherian.component_noetherian ⟨_, isAffineOpen_top X⟩

namespace ChartEff

local macro "SCH " X:ident ", " t:term : term =>
  `(ALL (R : Type) [CommRing R] [ERep R] ($X:ident : SchFT R) [AGFrame $X], $t)






end ChartEff

end OAI.NumberTheory.Transcendence.Effective
