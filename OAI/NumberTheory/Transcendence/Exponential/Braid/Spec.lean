module

public import OAI.NumberTheory.Transcendence.Exponential.Braid.Mask
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
public import OAI.NumberTheory.Transcendence.Arith.Often
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs

/-!
# Two-gate obstruction

Proof-independent interface between readout (adapted from P4 §§19–20)
and the obstruction argument (including a variant of P4 §§13–14 pricing).

Two arithmetic gate families on a large state, controlled by labels on two
rails, cannot have both properties (under the size/height hypotheses):

* The reference circuit can nearly produce a certain tensor, especially
  two shared labels (each among three sites). There is freedom to change
  the gates by low rank terms; the norms of all these parameters are unrestricted.
* At many embeddings both gates have a `CleanNear` approximation. The low rank
  terms again need not be small in norm.

The synthesized contradiction will combine a Euclidean tensor price gap with
a quantitative height transfer, via the common Tensor library. In contrast to
the plan mentioned in the Mask file, we can handle wraps with a digit split
rather than a separate catalyst.

Numerics use natural logs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

open Arith MatrixApprox

/-- External labels (payloads `A`, `B`; idle `U`; rails `X`, `Y`) and
the two return legs (`R`, `V`) of the rails in our circuit.
A return value like `sendA a x` is set from the first rail `x` and
the value `a` of the A label at the A site. -/
structure Shape where
  A : Type
  B : Type
  U : Type
  X : Type
  Y : Type
  R : Type
  V : Type
  [finA : Fintype A]
  [finB : Fintype B]
  [finU : Fintype U]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finR : Fintype R]
  [finV : Fintype V]
  [neA : Nonempty A]
  [neB : Nonempty B]
  [neU : Nonempty U]
  [neX : Nonempty X]
  [neY : Nonempty Y]
  [neR : Nonempty R]
  [neV : Nonempty V]
  sendA : A → X → R
  sendB : B → Y → V

namespace Shape

attribute [instance] finA finB finU finX finY finR finV
attribute [instance] neA neB neU neX neY neR neV

variable (P : Shape)

abbrev Msg := P.A × P.B × P.U



open scoped Classical in
/-- Reference success, with changes allowed up to absolute rank `r`.
The circuit entry is zero if either return value from the two intermediate
sites fails to match at the terminal site, which entails a zero target
entry, so we give the test only under these matching conditions. -/
def Reach (r h : ℝ) {S : Type} [Fintype S]
    (ga : P.X → Matrix S S ℂ) (gb : P.Y → Matrix S S ℂ) : Prop :=
  ∃ (A : P.X → Matrix S S ℂ) (B : P.Y → Matrix S S ℂ),
    (∀ x, LowRank r (A x - ga x)) ∧
    (∀ y, LowRank r (B y - gb y)) ∧
    ∃ (α : P.A → ℂ) (β : P.B → ℂ) (γ : P.Msg → P.X → P.Y → ℂ)
      (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ),
      ∀ (o o' : P.Msg) x x' y y' a b,
        P.sendA a x = P.sendA o'.1 x' →
        P.sendB b y = P.sendB o'.2.1 y' →
        ‖α a * β b * γ o' x' y' * (j * B y * A x * i) o' o -
          (if o = o' ∧ x = x' ∧ y = y' ∧ a = o.1 ∧ b = o.2.1 then 1 else 0)‖ ≤ Real.exp h

end Shape

open Filter


end OAI.NumberTheory.Transcendence.Exponential.Braid
