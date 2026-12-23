module

public import OAI.NumberTheory.Transcendence.Eff.Relations
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
public import OAI.NumberTheory.Transcendence.Eff.IdealMembershipSpec
public import Mathlib.RingTheory.Etale.Basic

/-!
# Algorithmic polynomial rings

* `Relations.syzOver_mvPoly`: compute syzygies, unit ideal test, elimination
  of variables, for polynomial rings in finite variables over any
  Noetherian base ring supporting ring operations, `linRel` and `unitTest`
  (e.g., a field with field operations and equality test).
* Hence general elimination (`contract_mvPoly`), membership in ideals
  (including many variables; `mem_mvPoly`, `MvIdealDec.assemblyStep`).
* Separately (`EffFormal`): semidecide formal smoothness, formal
  unramifiedness and formal étaleness of presented algebras, over any
  base supporting `enumRing` (no equality decision needed).

Recall ideals are represented by finite lists of generators.
Open (or open scoped) `OAI.NumberTheory.Transcendence.Effective.Relations` for
`eff` rules for membership, intersections, contractions etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

namespace Relations

open MvPolynomial

/-- Inputs to adjoin finitely many variables. -/
scoped macro "MSYZ " R:ident σ:ident ", " b:term : term =>
  `(SYZ $R, ALL ($σ:ident : Type*) [ERep $σ], finData $σ ⟶ₑ $b)

/-- Effective syzygies on S and elimination to R. -/
def syzOver (R S : Type*) [CommRing R] [CommRing S] [ERep R] [ERep S] [Algebra R S] : ETask :=
  linRel S S ∧ₑ unitTest S ∧ₑ contract (algebraMap R S)

theorem syzOver_self :
    Can (RELS R, linRel R R ⟶ₑ unitTest R ⟶ₑ syzOver R R) := by
  unfold syzOver
  simp only [Algebra.algebraMap_self]
  eff









@[scoped effect] theorem comap_algHom :
    Can (RELS S, RELS T, ALL (R : Type*) [CommRing R] [Algebra R S] [Algebra R T]
      (f : S →ₐ[R] T), contract f.toRingHom ⟶ₑ
      INPUT I : Ideal T, getE (I.comap f)) := by
  eff_intro' S T R f +h
  eff_apply h



section ManyVars

variable {R σ : Type*} [CommRing R]

/-- Set variables outside s to zero. -/
def restrictVars (s : Finset σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial s R := by
  classical
  exact aeval (fun i => if h : i ∈ s then X ⟨i,h⟩ else 0)

theorem restrictVars_comp (s : Finset σ) :
    (restrictVars (R := R) s).comp (rename Subtype.val) = AlgHom.id _ _ := by
  classical
  ext i
  simp [restrictVars]

theorem rename_restrictVars {s : Finset σ} {p : MvPolynomial σ R}
    (h : p.vars ⊆ s) :
    rename Subtype.val (restrictVars s p) = p := by
  obtain ⟨q, e⟩ := exists_rename_eq_of_vars_subset_range p (Subtype.val (p := (· ∈ s)))
    Subtype.val_injective (fun i hi => ⟨⟨i, h hi⟩, rfl⟩)
  rw [← e, ← AlgHom.comp_apply (restrictVars s), restrictVars_comp]
  rfl

@[effect] theorem can_restrictVars :
    Can (RELS R, ALL (σ : Type*) [ERep σ], ringOps R ⟶ₑ decEqE σ ⟶ₑ
      INPUT s : Finset σ, getE (restrictVars (R := R) s)) := by
  unfold restrictVars
  eff



end ManyVars

end Relations


namespace EffFormal

open MvPolynomial

variable {R σ T : Type*} [CommRing R] [CommRing T] [Algebra R T]


local macro "ALG " R:ident T:ident ", " b:term : term =>
  `(ALL ($R:ident : Type*) ($T:ident : Type*) [CommRing $R] [CommRing $T] [Algebra $R $T] [ERep $T], $b)



@[effect] theorem can_enum_algHom_mv :
    Can (ALG R T, ALL [ERep R] (σ : Type*) [ERep σ],
      finData σ ⟶ₑ ringOps T ⟶ₑ enumerate T ⟶ₑ getE (algebraMap R T) ⟶ₑ
      enumerate (MvPolynomial σ R →ₐ[R] T)) := by
  eff_intro' R T σ +_ +_ +_ +_
  eff_apply can_enum_surj (σ → T) _ aeval (fun f =>
    ⟨fun i => f (X i), by apply algHom_ext; intro i; rw [aeval_X]⟩)
  · eff
  · eff


@[effect] theorem can_semiEq_algHom_mv :
    Can (ALG R T, ALL [ERep R] (σ : Type*) [ERep σ],
      listAll σ ⟶ₑ getE (1 : R) ⟶ₑ semiEqE T ⟶ₑ
      semiEqE (MvPolynomial σ R →ₐ[R] T)) := by
  eff_intro' R T σ f g
  eff_semi_via ∀ i, f (X i) = g (X i)
  · eff
  · exact ⟨algHom_ext, by rintro rfl; simp⟩



/-- A presented algebra. -/
local macro "PRES " R:ident σ:ident I:ident ", " b:term : term =>
  `(ALL ($R:ident : Type*) [CommRing $R] [ERep $R] ($σ:ident : Type*) [ERep $σ],
    enumRing $R ⟶ₑ finData $σ ⟶ₑ INPUT $I:ident : Ideal (MvPolynomial $σ $R), $b)


/-- Testing formal unramifiedness on a universal pair of maps. -/
theorem formallyUnramified_iff (I : Ideal (MvPolynomial σ R)) :
    let a := rename (R := R) (Sum.inl : σ → σ ⊕ σ)
    let b := rename (R := R) (Sum.inr : σ → σ ⊕ σ)
    let D := Ideal.span (Set.range fun i => a (X i) - b (X i))
    Algebra.FormallyUnramified R (MvPolynomial σ R ⧸ I) ↔
      D ≤ I.map a ⊔ I.map b ⊔ D ^ 2 := by
  intro a b D
  let U := I.map a ⊔ I.map b ⊔ D ^ 2
  let qI := Ideal.Quotient.mkₐ R I
  have mem i : a (X i) - b (X i) ∈ D := Ideal.subset_span (Set.mem_range_self _)
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  constructor
  · intro inj
    let q := Ideal.Quotient.mkₐ R U
    have ker : RingHom.ker q = U := Ideal.mk_ker
    have la : I.map a ≤ U := le_sup_left.trans le_sup_left
    have lb : I.map b ≤ U := le_sup_right.trans le_sup_left
    let f := Ideal.Quotient.liftₐ I (q.comp a) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (la (Ideal.mem_map_of_mem a hx))
    let g := Ideal.Quotient.liftₐ I (q.comp b) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (lb (Ideal.mem_map_of_mem b hx))
    have sq : (D.map q) ^ 2 = ⊥ := by
      rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, ker]
      exact le_sup_right
    have eq : f = g := by
      apply inj _ sq
      apply Ideal.Quotient.algHom_ext
      apply algHom_ext
      intro i
      change Ideal.Quotient.mk _ (q (a (X i))) = Ideal.Quotient.mk _ (q (b (X i)))
      rw [Ideal.Quotient.eq, ← map_sub]
      exact Ideal.mem_map_of_mem q (mem i)
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun eq (qI (X i)))
  · intro le T _ _ J sq f g h
    let t := aeval (R := R) (Sum.elim (fun i => f (qI (X i))) (fun i => g (qI (X i))))
    have ta : t.comp a = f.comp qI := by ext; simp [t,a]
    have tb : t.comp b = g.comp qI := by ext; simp [t,b]
    have td : D.map t ≤ J := by
      apply Ideal.map_le_iff_le_comap.mpr
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change t (_ - _) ∈ J
      rw [map_sub, ← AlgHom.comp_apply, ← AlgHom.comp_apply t b, ta, tb]
      exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h (qI (X i)))
    have ui : U ≤ RingHom.ker t := by
      refine sup_le (sup_le (Ideal.map_le_iff_le_comap.mpr ?_)
        (Ideal.map_le_iff_le_comap.mpr ?_)) ?_
      · intro x hx
        change (t.comp a) x = 0
        rw [ta, AlgHom.comp_apply, show qI x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      · intro x hx
        change (t.comp b) x = 0
        rw [tb, AlgHom.comp_apply, show qI x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      · rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, eq_bot_iff, ← sq]
        exact pow_le_pow_left' td _
    apply Ideal.Quotient.algHom_ext
    rw [← ta, ← tb]
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub]
    exact ui (le (mem i))



end EffFormal
end OAI.NumberTheory.Transcendence.Effective
