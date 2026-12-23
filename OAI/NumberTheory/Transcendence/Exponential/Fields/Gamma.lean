module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Gamma value identities; labels

Here we provide the real beta integral and Gamma reflection identity in a
form convenient for rational arguments. Also, we work out labels as needed
in Paper 3: we define the expected Gamma label, show distinct arguments
in (0,1) give non-proportional labels, and reduce computing actual labels
to beta integrals. See later files for the actual label theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex Set MeasureTheory
open scoped Real

/-! ## Real beta integral -/

theorem real_beta_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo 0 1) ∧
    Real.Gamma a * Real.Gamma b = Real.Gamma (a + b) *
      ∫ x : ℝ in Ioo 0 1, x ^ (a - 1) * (1 - x) ^ (b - 1) := by
  have he : EqOn (fun x : ℝ => (x : ℂ) ^ ((a : ℂ) - 1) * (1 - x) ^ ((b : ℂ) - 1))
      (fun x => ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ)) (Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [ofReal_mul, ofReal_cpow hx.1.le, ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    push_cast
    rfl
  have ha' : 0 < (a : ℂ).re := ha
  have hb' : 0 < (b : ℂ).re := hb
  constructor
  · have h := ((betaIntegral_convergent ha' hb').1.mono_set Ioo_subset_Ioc_self)
    exact (h.congr_fun he measurableSet_Ioo).integrable.re
  · apply ofReal_injective
    rw [ofReal_mul, ofReal_mul, ← Gamma_ofReal, ← Gamma_ofReal, ← Gamma_ofReal, ofReal_add,
      Gamma_mul_Gamma_eq_betaIntegral ha' hb', betaIntegral,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo he, integral_complex_ofReal]

/-! ## Reflection -/




variable {x y : ℚ}

theorem rat_noninteger_iff : (¬ ∃ n : ℤ, x = n) ↔ Int.fract x ≠ 0 := by
  simpa using not_congr (Int.fract_eq_fract (a := x) (b := 0)).symm

theorem rat_fract_ne_zero (hx : x ∈ Ioo 0 1) : Int.fract x ≠ 0 := by
  rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩]
  exact hx.1.ne'

theorem Gamma_rat_ne_zero (hx : Int.fract x ≠ 0) : Gamma x ≠ 0 := by
  apply Gamma_ne_zero
  rintro n h
  exact rat_noninteger_iff.mpr hx ⟨-(n : ℤ), by exact_mod_cast h⟩







/-! ## Expected labels -/











abbrev GammaGal := qbar ≃ₐ[ℚ] qbar


variable (σ : GammaGal)










open scoped ComplexConjugate

def GammaGal.conj : GammaGal := (Complex.conjAe.restrictScalars ℚ).restrictNormal qbar

theorem GammaGal.coe_conj (x : qbar) : (GammaGal.conj x : ℂ) = conj (x : ℂ) :=
  (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes qbar x












/-! ## Reduction to beta integrals -/

private theorem additive_vanish {V : Type*} [AddCommGroup V] [Module ℚ V] (m : ℕ) (f : ℕ → V)
    (hm : 1 < m)
    (hend : f 1 + f (m - 1) = 0)
    (hadd : ∀ a, 0 < a → a + 1 < m → f a + f 1 = f (a + 1)) :
    ∀ a, 0 < a → a < m → f a = 0 := by
  have hind : ∀ a, 0 < a → a < m → f a = a • f 1 := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => simp
    | succ a ha ih =>
      intro h
      rw [← hadd a ha h, ih (by omega), add_smul, one_smul]
  have h : f 1 = 0 := by
    rw [← smul_eq_zero_iff_right (show (m : ℚ) ≠ 0 by positivity), Nat.cast_smul_eq_nsmul]
    calc
      m • f 1 = (1 + (m - 1)) • f 1 := by rw [Nat.add_sub_of_le hm.le]
      _ = 0 := by rw [add_smul, one_smul, ← hind (m - 1) (by omega) (by omega), hend]
  intro a ha h'
  rw [hind a ha h', h, smul_zero]


/-- Beta at rational arguments. -/
def betaQ (x y : ℚ) : ℂ := betaIntegral x y


theorem exists_num_den (hx : x ∈ Ioo 0 1) :
    ∃ a m : ℕ, 0 < a ∧ a < m ∧ a / (m : ℚ) = x := by
  have hn := Rat.num_pos.mpr hx.1
  have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have he : x.num.toNat / (x.den : ℚ) = x := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le, Rat.num_div_den]
  refine ⟨x.num.toNat, x.den, by omega, ?_, he⟩
  exact_mod_cast (div_lt_one hd).mp (he.trans_lt hx.2)


/-! ## Reading labels via residues -/

section

variable {m : ℕ} [NeZero m]

/-- Fraction with denominator m as a function of the numerator residue. -/
def fracRep (e : ZMod m) : ℚ := e.val / (m : ℚ)

theorem fracRep_mem (e : ZMod m) : fracRep e ∈ Ico 0 1 :=
  ⟨by unfold fracRep; positivity,
   (div_lt_one (by exact_mod_cast Nat.pos_of_neZero m)).mpr (by exact_mod_cast e.val_lt)⟩

theorem fracRep_pos {e : ZMod m} (he : e ≠ 0) : 0 < fracRep e := by
  have : 0 < e.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero e).mp he)
  unfold fracRep
  have hm := Nat.pos_of_neZero m
  positivity

theorem fracRep_natCast (a : ℕ) : fracRep (a : ZMod m) = Int.fract (a / (m : ℚ)) := by
  rw [← Int.fract_eq_self.mpr (fracRep_mem _), Int.fract_eq_fract]
  refine ⟨-(↑(a / m) : ℤ), ?_⟩
  rw [fracRep, ZMod.val_natCast, ← sub_div, div_eq_iff (by exact_mod_cast NeZero.ne m),
    Int.cast_neg, Int.cast_natCast, neg_mul, mul_comm, ← Nat.cast_mul]
  have : (↑(m * (a / m)) : ℚ) + ↑(a % m) = ↑a := by rw [← Nat.cast_add, Nat.div_add_mod]
  linarith

theorem fracRep_add (a b : ZMod m) : fracRep (a + b) = Int.fract (fracRep a + fracRep b) := by
  conv_lhs =>
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add,
      fracRep_natCast, Nat.cast_add, add_div]
  rfl

theorem fracRep_neg {e : ZMod m} (he : e ≠ 0) : fracRep (-e) = 1 - fracRep e := by
  have hepos := fracRep_pos he
  have h := fracRep_add e (-e)
  have h' : Int.fract (fracRep (-e)) = Int.fract (-fracRep e) := by
    rw [Int.fract_eq_fract, sub_neg_eq_add, add_comm]
    rw [add_neg_cancel, show fracRep (0 : ZMod m) = 0 by simp [fracRep]] at h
    exact (not_iff_not.mp rat_noninteger_iff).mpr h.symm
  have hf := Int.fract_eq_self.mpr (fracRep_mem e)
  rwa [Int.fract_eq_self.mpr (fracRep_mem _), Int.fract_neg (hf.trans_ne hepos.ne'), hf] at h'




theorem fracRep_mul_natCast (e : ZMod m) (a : ℕ) :
    fracRep (e * (a : ZMod m)) = Int.fract (a * fracRep e) := by
  rw [fracRep, fracRep]
  conv_lhs => rw [mul_comm, ← ZMod.natCast_zmod_val e, ← Nat.cast_mul]
  rw [← fracRep, fracRep_natCast, Nat.cast_mul, mul_div_assoc]




end

/-! ## Particular beta values -/

theorem betaQ_ne_zero (hx : 0 < x) (hy : 0 < y) : betaQ x y ≠ 0 := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hy' : 0 < (y : ℂ).re := by simpa using hy
  have h := mul_ne_zero (Gamma_ne_zero_of_re_pos hx') (Gamma_ne_zero_of_re_pos hy')
  rw [Gamma_mul_Gamma_eq_betaIntegral hx' hy'] at h
  exact right_ne_zero_of_mul h

theorem gamma_quarter_sq_div : Gamma (1 / 4) ^ 2 / (√π : ℂ) = betaQ (1 / 4) (1 / 4) := by
  have h : 0 < (1 / 4 : ℂ).re := by norm_num
  rw [betaQ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, betaIntegral_eq_Gamma_mul_div _ _ h h,
    _root_.sq, show (1 / 4 : ℂ) + 1 / 4 = ((1 / 2 : ℝ) : ℂ) by norm_num, Gamma_ofReal,
    Real.Gamma_one_half_eq]


end OAI.NumberTheory.Transcendence.Exponential
