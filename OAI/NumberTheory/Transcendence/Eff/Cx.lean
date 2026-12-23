module

public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiData
public import OAI.NumberTheory.Transcendence.Eff.VectorMap

/-! # Effective cochain complexes

Modules, maps, enumeration, semidecision of equality.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.CxEff

/-- Represented cochain complexes. -/
scoped macro "RCX " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X b =>
    `(ALL ($X:ident : Cx) [∀ i, ERep (Cx.E $X i)], $b)

/-- Effective cochain complexes. -/
scoped macro "ECX " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X b =>
    `(RCX $X, cxOps $X ⟶ₑ $b)

@[effect] lemma f :
    Can (RCX X Y, INPUT g : X ⟶ₖ Y, getE g.f) := by
  eff_intro' X Y (g,h)
  eff_apply h

@[effect] lemma mk :
    Can (RCX X Y, INPUT g, ALL h, getE (⟨g,h⟩ : X ⟶ₖ Y)) := by
  eff_intro' X Y (g,hg) h
  eff_apply hg

@[effect] lemma id :
    Can (RCX X, getE (Cx.Hom.id X)) := by
  eff_intro' X i
  rw [Cx.Hom.id_f]
  eff

@[effect] lemma comp :
    Can (RCX X Y Z, INPUT (g : Y ⟶ₖ Z) (h : X ⟶ₖ Y), getE (g.comp h)) := by
  eff_intro' X Y Z g h i
  rw [Cx.Hom.comp_f]
  eff

@[effect] lemma cat_id :
    Can (RCX X, getE (𝟙 X)) := by
  eff_intro' X
  eff_apply id X

@[effect] lemma cat_comp :
    Can (RCX X Y Z, INPUT (g : X ⟶ Y) (h : Y ⟶ Z), getE (g ≫ h)) := by
  eff_intro' X Y Z g h
  rw [Cx.comp_eq]
  eff

@[effect] lemma hom_addOps :
    Can (RCX X Y, (INPUT i, addGroupOps (Y.E i)) ⟶ₑ addGroupOps (X ⟶ₖ Y)) := by
  eff_intro' X Y +_
  eff_split
  · eff_split
    · eff_intro i
      rw [Cx.Hom.zero_f]
      eff
    · eff_intro g h i
      rw [Cx.Hom.add_f]
      eff
  · eff_intro g i
    rw [Cx.Hom.neg_f]
    eff

example : Can (RCX X, ECX Y, addGroupOps (X ⟶ Y)) := by eff








/-! ## Enumeration and semidecision -/

@[effect] lemma semi_cycle :
    Can (ECX X, INPUT i, semiEqE (X.E (i+1)) ⟶ₑ
      INPUT x : X.E i, semi (X.Cycle x)) := by
  unfold Cx.Cycle
  eff

@[effect] lemma dec_cycle :
    Can (ECX X, INPUT i, decEqE (X.E (i+1)) ⟶ₑ
      INPUT x : X.E i, getE (X.Cycle x)) := by
  unfold Cx.Cycle
  eff

@[effect] lemma semi_bdry :
    Can (ECX X, INPUT i, enumerate (X.E (i-1)) ⟶ₑ semiEqE (X.E i) ⟶ₑ
      INPUT x : X.E i, semi (X.Bdry x)) := by
  eff_intro' X i x
  rw [Cx.bdry_iff (sub_add_cancel i 1)]
  eff





/-! ## Shifts -/

@[effect] lemma sign : Eff Cx.sign := by
  eff_intro i
  unfold Cx.sign
  eff_cases h : Even i
  · rw [Int.even_iff]
    eff
  · rw [Int.negOnePow_even _ h, Units.val_one]
    eff
  · rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h), Units.val_neg, Units.val_one]
    eff


@[effect] lemma shift_val :
    Can (RCX X, ALL i n : ℤ, getE (@Cx.shift.val X i n)) := by
  eff_intro' X i n (x,h)
  eff_apply h

@[effect] lemma shift_mk :
    Can (RCX X, ALL (i n j : ℤ) (h : i+n=j), getE (Cx.shift.mk (X := X) h)) := by
  eff_intro' X i n j h
  subst j
  eff_intro (x,h)
  eff_apply h

@[effect] lemma shift_ops :
    Can (ECX X, INPUT n, cxOps (X.shift n)) := by
  eff_intro' X n
  eff_split
  · eff_intro i
    eff_change addGroupOps (X.E (i+n))
    eff
  · eff_intro i j h x
    rw [← Cx.shift.mk_val ((X.shift n).d h x), Cx.shift.val_d]
    eff

@[effect] lemma shift_smul :
    Can (RCX X, ALL (R : Type*) [Ring R] [X.Scalar R] [ERep R] (i n : ℤ),
      smulOps R (X.E (i+n)) ⟶ₑ smulOps R ((X.shift n).E i)) := by
  eff_intro' X R i n +h
  eff_apply h

@[effect] lemma shift_enumerate :
    Can (RCX X, ALL i n : ℤ, enumerate (X.E (i+n)) ⟶ₑ enumerate ((X.shift n).E i)) := by
  eff_intro' X i n +h
  eff_apply h

@[effect] lemma shift_semiEqE :
    Can (RCX X, ALL i n : ℤ, semiEqE (X.E (i+n)) ⟶ₑ semiEqE ((X.shift n).E i)) := by
  eff_intro' X i n +h
  eff_apply h

@[effect] lemma shift_decEqE :
    Can (RCX X, ALL i n : ℤ, decEqE (X.E (i+n)) ⟶ₑ decEqE ((X.shift n).E i)) := by
  eff_intro' X i n +h
  eff_apply h

@[effect] lemma shift_map :
    Can (RCX X Y, INPUT (g : X ⟶ₖ Y) (n : ℤ), getE (g.shift n)) := by
  eff_intro' X Y g n i x
  rw [← Cx.shift.mk_val ((g.shift n).f i x), Cx.Hom.val_shift]
  eff


end OAI.NumberTheory.Transcendence.Effective.CxEff
