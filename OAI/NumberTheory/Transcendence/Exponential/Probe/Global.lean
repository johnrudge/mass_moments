module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Spec
public import Mathlib.NumberTheory.Padics.PadicNumbers
import OAI.NumberTheory.Transcendence.Exponential.Probe.Local
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From packets to the lift obstruction

We show how an abundance of residue packets would violate `Lift.NoLift`.
By averaging, the padding symmetry wins a positive fraction of the time on
a positive fraction of test coordinates. For the numeric setup we use a
separate budget assertion `Supply`, proved elsewhere.

Here we work directly with the final board (including modulus, cells, etc.).
We construct both reference and masking certificates, the latter whenever
the local win indicators are numerous enough (subject to some size conditions).
We also verify the Chinese remaindering for carrier covariance: all identities
needed by the lift can be checked one prime at a time. No independence (of
Galois images, win events, etc.) is needed.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

/-! ### Shift-surjectivity and uniform fibers -/

namespace Shiftable

variable {X Y : Type*} [AddGroup Y] {f : X → Y}

theorem uniform [Finite X] [Finite Y] (h : Shiftable f) :
    ∃ e : X ≃ Y × Fin (Nat.card X / Nat.card Y), ∀ x, (e x).1 = f x := by
  let Z := {x // f x = 0}
  choose g hg using fun y => h (-y)
  let s (y : Y) : {x // f x = y} ≃ Z :=
    (g y).subtypeEquiv fun x => by rw [hg, ← sub_eq_add_neg, sub_eq_zero]
  let t := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv s)
  have hc : Nat.card X = Nat.card Y * Nat.card Z := (Nat.card_congr t).trans (Nat.card_prod _ _)
  rw [Nat.div_eq_of_eq_mul_right Nat.card_pos hc]
  exact ⟨t.trans (.prodCongr (.refl _) (Finite.equivFin Z)), fun _ => rfl⟩

theorem reference {B : Board} {pad : B.Pad}
    (h : ∀ k, Shiftable fun z i => B.reads pad i k z) : B.Reference pad := by
  choose e he using fun k => uniform (h k)
  exact ⟨_, Nat.zero_lt_of_lt (e 0 0).2.isLt, fun k => ⟨e k, fun z i => congrFun (he k z) i⟩⟩

end Shiftable

namespace Board

variable {I : Type}

structure CRT (B : Board) (p : I → Nat.Primes) where
  iso : ZMod B.n ≃+* ((i : I) → ZMod (p i))

namespace CRT

variable {B : Board} {p : I → Nat.Primes} (R : B.CRT p)

def red (i : I) : ZMod B.n →+* ZMod (p i) :=
  (Pi.evalRingHom _ i).comp R.iso.toRingHom

theorem ext_red (x y) (h : ∀ i, R.red i x = R.red i y) : x = y :=
  R.iso.injective (funext h)

theorem red_symm (i : I) (x) : R.red i (R.iso.symm x) = x i :=
  congrFun (R.iso.apply_symm_apply x) i

theorem lift_unit (u : (i : I) → (ZMod (p i))ˣ) :
    ∃ v : (ZMod B.n)ˣ, ∀ i, R.red i v = u i := by
  let w : ((i : I) → ZMod (p i))ˣ :=
    ⟨fun i => u i, fun i => (u i).inv, funext fun i => (u i).mul_inv, funext fun i => (u i).inv_mul⟩
  exact ⟨Units.mapEquiv R.iso.symm.toMulEquiv w, fun i => R.red_symm i w⟩

theorem exists_crt [Fintype I] (hp : Function.Injective p)
    (hn : B.n = ∏ i, (p i : ℕ)) : Nonempty (B.CRT p) := by
  refine ⟨⟨(ZMod.ringEquivCongr hn).trans (ZMod.prodEquivPi _ ?_)⟩⟩
  intro i j hij
  exact (Nat.coprime_primes (p i).2 (p j).2).mpr fun h => hij (hp (Subtype.ext h))

/-! ### Chinese remaindering the tests -/

def split : B.Label ≃ ((i : I) → B.Tag (p i)) where
  toFun z i := (R.red i ∘ z.1, R.red i ∘ z.2)
  invFun t := (fun a => R.iso.symm (fun i => (t i).1 a), fun a => R.iso.symm (fun i => (t i).2 a))
  left_inv _ := Prod.ext (funext fun _ => R.iso.symm_apply_apply _)
    (funext fun _ => R.iso.symm_apply_apply _)
  right_inv _ := funext fun _ => Prod.ext (funext fun _ => R.red_symm ..)
    (funext fun _ => R.red_symm ..)

def decomp : B.Sig ≃ (B.Cell → (i : I) → B.Tag (p i)) :=
  Equiv.piCongrRight fun _ => R.split

variable {Γ : Type} [One Γ]





/-! ### Packing the follower digits -/

open Braid Packet


end CRT

variable [Fintype I]


namespace CRT

open Braid Packet

variable {B : Board} {p : I → Nat.Primes} (R : B.CRT p)
variable {Γ : Type} [One Γ]



end CRT
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

open Filter Arith

/-! ### Elementary averaging over clopens -/

section

open MeasureTheory
open scoped Often

variable {I : Type} [Fintype I] [Nonempty I]

/-- Simultaneous success some positive fraction of the time. -/
theorem simultaneous {δ : ℝ} (hδ : 0 < δ)
    (s : I → Set GQ) (hs : ∀ i, IsClopen (s i)) (hm : ∀ i, δ ≤ haarGQ.real (s i)) :
    Often (δ / 2) fun g =>
      (Nat.card I : ℝ) * (δ / 2) ≤ ∑ i, (s i).indicator (1 : GQ → ℝ) g := by
  let m : ℝ := Nat.card I
  have hp : 0 < m := Nat.cast_pos.mpr Nat.card_pos
  let F (g : GQ) : ℝ := ∑ i, (s i).indicator 1 g
  let a := m * (δ / 2)
  let U := {g | a ≤ F g}
  have hU : IsClopen U := by
    let N (g : GQ) : ℕ := ∑ i, (s i).indicator 1 g
    have hN : Continuous N :=
      continuous_finsetSum _ fun i _ => (hs i).continuous_indicator continuous_const
    have hNF g : (N g : ℝ) = F g := by simp [N, F, Set.indicator]
    have hEq : U = N ⁻¹' {n | a ≤ (n : ℝ)} := by ext; simp [U, hNF]
    rw [hEq]
    exact (isClopen_discrete _).preimage hN
  refine ⟨U, hU, ?_, fun _ => id⟩
  have hsum : m*δ ≤ a + m*haarGQ.real U := by
    have hi i : Integrable ((s i).indicator (1 : GQ → ℝ)) haarGQ :=
      (integrable_const _).indicator (hs i).isOpen.measurableSet
    have ht : Integrable (fun g => m * U.indicator 1 g) haarGQ :=
      ((integrable_const _).indicator hU.isOpen.measurableSet).const_mul _
    calc
      _ = ∑ _i : I, δ := by simp [m, Nat.card_eq_fintype_card]
      _ ≤ ∫ g, F g ∂haarGQ := by
        unfold F
        rw [integral_finsetSum _ fun i _ => hi i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_indicator_one (hs i).isOpen.measurableSet]
        exact hm i
      _ ≤ ∫ g, a + m * U.indicator 1 g ∂haarGQ := by
        refine integral_mono (integrable_finsetSum _ fun i _ => hi i)
          ((integrable_const a).add ht) ?_
        intro g
        change F g ≤ a + _
        by_cases h : g ∈ U
        · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
          apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ a by unfold a; positivity))
          have : m = ∑ _i : I, (1 : ℝ) := by simp [m, Nat.card_eq_fintype_card]
          rw [this]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : g ∈ s i <;> simp [h]
        · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
          exact le_of_not_ge h
      _ = _ := by
        rw [integral_add (integrable_const a) ht, integral_const, integral_const_mul,
          integral_indicator_one hU.isOpen.measurableSet]
        simp
  apply le_of_mul_le_mul_left _ hp
  unfold a at hsum
  linarith only [hsum]

end

namespace Board

open PolyAction
open scoped Matrix

variable {B : Board}

/-! ### Covariance: local pads -/


namespace CRT

variable {I : Type} {p : I → Nat.Primes} (R : B.CRT p)

theorem red_int {A D : Type} (M : Matrix A D ℤ) (i : I) :
    (M.map (Int.castRingHom (ZMod B.n))).map (R.red i) =
      M.map (Int.castRingHom (ZMod (p i))) := by
  ext a d
  exact map_intCast (R.red i) _




/-! ### Lift data from budget and packets -/

variable [Fintype I] {C f : ℕ} {Γ : Subgroup GQ}



end CRT
end Board

/-! ### The numeric setup -/

/-- Updating a board with modulus, rails and cells. -/
public structure Kit where
  n : ℕ
  m : ℕ
  U : ℕ
  r : ℕ
  c : ℕ
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_r : NeZero r]
  [nz_c : NeZero c]

attribute [instance] Kit.nz_n Kit.nz_m Kit.nz_U Kit.nz_r Kit.nz_c

@[expose] public def Board.expand (B : Board) (K : Kit) : Board :=
  { B with
    n := K.n
    m := K.m
    U := K.U
    r := K.r
    c := K.c
    nz_n := inferInstance
    nz_m := inferInstance
    nz_U := inferInstance
    nz_r := inferInstance
    nz_c := inferInstance }



end OAI.NumberTheory.Transcendence.Exponential.Probe
