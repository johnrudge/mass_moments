module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Filter.Curry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Analytic transfer

This is the source-to-endpoint transfer in ME, for Tate as well as CM targets.

Conceptually one wants to move exponential-polynomial jets from the source
point α to the endpoint 0, compensating for the factor exp(α). Fourier
coefficients at the source can be imposed arithmetically under the binomial
hypothesis; Taylor extrapolation makes the endpoint tests tiny beside a cusp.

Here we dualize the transfer: rather than translating a function in the
time variable explicitly, approximate the test monomial at the endpoint
by a short linear combination of source tests. The error is estimated by
Taylor's series of an exponential (one variable); to get smallness of
the resulting combination we then just use high-order Schwarz in q.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open PowerSeries Complex Metric

variable {R : Type*} [CommSemiring R]






private lemma pow_error {u : ℂ} {δ : ℝ} (h : ‖u - 1‖ ≤ δ) (hδ : δ ≤ 1) (n : ℕ) :
    ‖u^n - 1‖ ≤ 2^n * δ := by
  have hu : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, norm_one (α := ℂ)]
  have hd : 0 ≤ δ := (norm_nonneg _).trans h
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [show u^(n+1) - 1 = u^n - 1 + u^n * (u-1) by ring]
    grw [norm_add_le, ih, norm_mul, norm_pow, hu, h]
    rw [pow_succ]
    linarith

/-- Effect of the truncation and of using approximate b, before Cauchy. -/
private lemma trunc_error {u w : ℂ} {δ A : ℝ} (h : ‖u - 1‖ ≤ δ) (hδ : δ ≤ 1)
    (hw : ‖w‖ ≤ A) {H : ℕ} (hp : 0 < H) (hH : 2*A ≤ H) (n : ℕ) :
    ‖u^n * (exp w * (∑ j ∈ Finset.range H, (-w)^j / j.factorial)) - 1‖ ≤
      2^n * (δ + Real.exp A * (A^H * (Real.exp H / H^H) * 2)) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hw
  have hu : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, norm_one (α := ℂ)]
  have hw' : ‖-w‖ / H.succ ≤ 1/2 := by
    rw [norm_neg, div_le_iff₀ (by positivity), Nat.cast_succ]
    linarith
  have hf : ((H.factorial : ℝ))⁻¹ ≤ Real.exp H / H^H := by
    rw [le_div_iff₀' (by positivity), ← div_eq_mul_inv]
    exact Real.pow_div_factorial_le_exp _ (by positivity) _
  rw [show ∀ z, u^n * (exp w * z) - 1 =
    u^n - 1 - u^n * (exp w * (exp (-w) - z)) from fun z => by
      rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero]; ring]
  grw [norm_sub_le, pow_error h hδ, norm_mul, norm_mul, norm_pow, hu,
    norm_exp_le_exp_norm, exp_bound' hw', norm_neg, hw]
  rw [mul_add, div_eq_mul_inv (‖w‖^H)]
  gcongr

def jetErr (A δ : ℝ) (H D S L : ℕ) : ℝ :=
  (L+1 : ℝ)^L * ((D+1 : ℝ)^S *
    (2^D * (δ + Real.exp A * (A^H * (Real.exp H / H^H) * 2))))




/-! ## Source equations -/

namespace Param










variable {a κ θ : ℂ} {r : ℕ}



/-! ## Estimates and transfer conclusion -/

variable (p)






variable {p} {c V A : ℝ}




end Param


namespace Param


/-! ## Fixed-degree quantification from parameter estimates -/

open Filter




end Param

open Filter


end OAI.NumberTheory.Transcendence.Exponential.ME
