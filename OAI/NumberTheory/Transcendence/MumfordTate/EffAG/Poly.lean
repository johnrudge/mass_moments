module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineAPI
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Basic

/-! # Effective polynomial presentations

This is algebra, not relying on the effective scheme API.
Basics of `Eqns` and `AP`. We prove the algorithms without needing
noetherianity (or even finite number of variables), giving `EqnsAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Some binder macros -/

namespace Symbolic

scoped macro "RR " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R], $t)

scoped macro "ER " R:ident ", " t:term : term =>
  `(RR $R, enumRing $R ⟶ₑ $t)

scoped macro "IDX " i:ident ", " t:term : term =>
  `(ALL ($i:ident : Type) [ERep $i], $t)

scoped macro "FIN " i:ident ", " t:term : term =>
  `(IDX $i, finData $i ⟶ₑ $t)

end Symbolic

open Symbolic

namespace EqnsEff

@[effect] lemma enum :
    Can (RR R, IDX ι, enumerate R ⟶ₑ enumerate ι ⟶ₑ enumerate (Eqns R ι)) := by
  eff_intro' R ι
  eff_enum Eqns.mk
  · exact fun x => ⟨_, rfl⟩
  · eff
  · eff

@[effect] lemma eqnsEq :
    Can (ER R, IDX ι, semiEqE ι ⟶ₑ semiEqE (Eqns R ι)) := by
  eff_intro' R ι E F
  eff_semi_via E.rels = F.rels
  · eff
  · cases E; cases F; simp





@[effect] lemma solves :
    Can (RR R, ER A, IDX ι,
      INPUT (E : Eqns R ι) (ρ : R →+* A) (a : ι → A), semi (E.Solves ρ a)) := by
  unfold Eqns.Solves; eff


@[effect] lemma apEnum :
    Can (RR R, enumerate R ⟶ₑ enumerate (AP R)) := by
  eff_intro' R
  eff_enum fun x : (Σ n, Eqns R (Fin n)) => AP.mk x.1 x.2
  · exact fun x => ⟨⟨x.n,x.eqns⟩,rfl⟩
  · eff
  · eff

@[effect] lemma apEq :
    Can (ER R, semiEqE (AP R)) := by
  eff_intro' R P Q
  let inj : AP R → Σ n, Eqns R (Fin n) := fun P => ⟨P.n,P.eqns⟩
  eff_semi_via inj P = inj Q
  · unfold inj; eff
  · exact ⟨fun h => congrArg (fun x => AP.mk x.1 x.2) h, congrArg inj⟩

end EqnsEff


end OAI.NumberTheory.Transcendence.Effective
