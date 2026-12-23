module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
import OAI.NumberTheory.Transcendence.Eff.ExternalDefs

/-!
# Archimedean embeddings over ℚ(i)

For a number field K containing a specified square root `i` of -1,
work with embeddings sending it to the standard square root of -1.
Every absolute value above infinity is accounted for.

This file provides notation for the embeddings of K obtained when
composing with embeddings of qbar, to index the archimedean places of
(possibly varying) extensions while leaving them implicit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.RootI
open NumberField

lemma I_mem_qbar : Complex.I ∈ qbar :=
  Effective.I_mem_qbar

def QI : qbar := ⟨Complex.I, I_mem_qbar⟩

@[simp] lemma coe_QI : (QI : ℂ) = Complex.I := rfl
lemma QI_sq : QI ^ 2 = -1 := Subtype.ext Complex.I_sq

/-- Orientation condition on a qbar embedding. -/
def Good (σ : qbar →+* ℂ) : Prop := σ QI = Complex.I

@[simp] lemma good_algebraMap : Good (algebraMap qbar ℂ) := rfl

lemma good_conj {σ : qbar →+* ℂ} (h : ¬ Good σ) :
    Good ((starRingEnd ℂ).comp σ) := by
  have he : σ QI ^ 2 = Complex.I ^ 2 := by rw [← map_pow, QI_sq, map_neg, map_one, Complex.I_sq]
  have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h
  unfold Good
  simp [he']

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  (i : RootI K) (v : InfinitePlace K)












end OAI.NumberTheory.Transcendence.Arith.RootI
