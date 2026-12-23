module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Torsion.Realize
public import OAI.NumberTheory.Transcendence.Arith.Local.CycBridge
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Block

/-!
# Adelic action in an integral Betti basis

For geometric cohomology cells with a complex embedding landing in
the algebraic numbers, here is the action `etAction` on the rational
space completed with respect to the Betti lattice. We package
it as a continuous adelic integral matrix representation in any
given integral basis.

`EtActionFacts` says the integral matrices agree with geometric
Galois transport in every ℓ-adic realization.

We also use `etPlus`, the action after appending the dual-Tate
(inverse cyclotomic) line.
-/

@[expose] public section
noncomputable section

open Matrix Module AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Groups MumfordTate Arith.Local

section

variable (K : IntermediateField ℚ ℂ)






end

namespace Cell

variable {k : Type} [Field k] (X : Cell (SchFT k))
variable (K : IntermediateField ℚ ℂ) {s : k →+* ℂ}
variable {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]

/-- A continuous adelic representation realizing the étale actions. -/
def RealizesEt (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) (ρ : GK K →* GL n ZHat) : Prop :=
  Continuous ρ ∧ ∀ (p : Nat.Primes) (σ : GK K),
    GeneralLinearGroup.map (stdEmb p) (X.etTrans p σ.val b b) = realize ρ p σ

open Classical in
/-- Adelic action; use for b an integral basis and s landing in K and qbar. -/
def etAction (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) : GK K →* GL n ZHat :=
  if h : ∃ ρ, X.RealizesEt K b ρ then h.choose else 1

attribute [irreducible] etAction

lemma realizesEt_etAction_of_exists {b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)}
    (h : ∃ ρ, X.RealizesEt K b ρ) :
    X.RealizesEt K b (X.etAction K b) := by
  rw [etAction, dite_eq_left h]
  exact h.choose_spec

lemma continuous_etAction (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) :
    Continuous (X.etAction K b) := by
  rw [etAction]; split
  · next h => exact h.choose_spec.1
  · exact continuous_const





/-- Continuity and integrality. -/
class EtActionFacts : Prop where
  continuous_etTrans {k : Type} [Field k] (X : Cell (SchFT k))
    {s : k →+* ℂ} {K : IntermediateField ℚ ℂ}
    (hs : LandsIn s qbar) (hK : LandsIn s K)
    (p : ℕ) [Fact p.Prime] {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) :
    Continuous (fun σ : GK K => X.etTrans p σ.val b b)
  exists_realizesEt {k : Type} [Field k] (X : Cell (SchFT k))
    {s : k →+* ℂ} {K : IntermediateField ℚ ℂ}
    (hs : LandsIn s qbar) (hK : LandsIn s K)
    {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    {b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)}
    (hb : X.IntegralBasis (Sp.pt s) i b) :
    ∃ ρ, X.RealizesEt K b ρ

variable {K} [EtActionFacts]
variable (hs : LandsIn s qbar) (hK : LandsIn s K)
variable {b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)}
variable (hb : X.IntegralBasis (Sp.pt s) i b)
include hs hK hb

lemma realize_etAction (p : Nat.Primes) (σ : GK K) :
    realize (X.etAction K b) p σ =
      GeneralLinearGroup.map (stdEmb p) (X.etTrans p σ.val b b) :=
  ((X.realizesEt_etAction_of_exists K
    (EtActionFacts.exists_realizesEt X hs hK hb)).2 p σ).symm

lemma proj_etAction (p : Nat.Primes) (σ : GK K) :
    GeneralLinearGroup.map ((algebraMap ℤ_[p] ℚ_[p]).comp (ZHat.proj p))
      (X.etAction K b σ) = X.etTrans p σ.val b b := by
  ext i j
  exact (stdEmb p).injective (congrArg (fun A => A.val i j)
    (X.realize_etAction hs hK hb p σ))

lemma etAction_inclusion {L : IntermediateField ℚ ℂ} (h : K ≤ L) :
    (X.etAction K b).comp (Subgroup.inclusion (GK_antitone h)) =
      X.etAction L b := by
  apply realize_ext
  intro p σ
  exact (X.realize_etAction hs hK hb p _).trans
    (X.realize_etAction hs (hK.mono h) hb p σ).symm


end Cell
end OAI.NumberTheory.Transcendence
