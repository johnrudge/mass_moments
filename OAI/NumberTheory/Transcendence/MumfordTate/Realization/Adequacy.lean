module

public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Defs
public import OAI.NumberTheory.Transcendence.Groups.VecSpan
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub

/-! Proof of adequacy for subspaces and morphisms. -/

public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys
open MumfordTate Deep Arith.Local Matrix

variable {K : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : Sys K n} {Y : Sys K m}

lemma matStable_et_iff (hx : X.Etale)
    (p : Nat.Primes) (σ) (B : Submodule ℚ (n → ℚ)) :
    MatStable (X.T (.et p σ)).val (vecSpan (algebraMap ℚ ℂ) B) ↔
      MatStable (X.rhoAdic p σ).val (vecSpan (algebraMap ℚ ℚ_[p]) B) := by
  rw [T_et, ← hx.map_rhoAdic]
  rw [← matStable_vecSpan_iff (stdEmb p), vecSpan_vecSpan,
    Subsingleton.elim ((stdEmb p).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ ℂ)]
  rfl

lemma matStable_pad_iff (p : Nat.Primes) (ι) (B : Submodule ℂ (n → ℂ)) :
    MatStable (X.T (.pad p ι)).val B ↔
      B.map (X.pp p ι).val.mulVecLin = X.dRSub B := by
  rw [matStable_iff_glSub, ← (glSub X.P).injective.eq_iff, ← glSub_mul]
  rfl

variable [NumberField K]

lemma matStable_pad_native (hx : X.IsDeRham)
    {B : Submodule ℚ (n → ℚ)} {D : Submodule K (n → K)}
    (hd : X.dRSub (vecSpan (algebraMap ℚ ℂ) B) = vecSpan (algebraMap K ℂ) D)
    (p : Nat.Primes) (ι) :
    MatStable (X.T (.pad p ι)).val (vecSpan (algebraMap ℚ ℂ) B) ↔
      (vecSpan (algebraMap ℚ (BD p)) B).map (X.ppD p ι).val.mulVecLin =
        vecSpan (toBD K ι) D := by
  rw [matStable_pad_iff, hd, ← (vecSpan_injective (pEmbed p ι)).eq_iff,
    vecSpan_map, hx.ppD_val, vecSpan_vecSpan, vecSpan_vecSpan,
    Subsingleton.elim ((pEmbed p ι).comp (algebraMap ℚ (BD p))) (algebraMap ℚ ℂ)]
  rw [show (pEmbed p ι).comp (toBD K ι) = algebraMap K ℂ from
    RingHom.ext (pEmbed_toBD K ι)]



omit [NumberField K] in
private lemma et_iff_native (hx : X.Etale) (hy : Y.Etale) (B : Matrix m n ℚ)
    (p : Nat.Primes) (σ) :
    B.map (algebraMap ℚ ℂ) * (X.rho p σ).val =
      (Y.rho p σ).val * B.map (algebraMap ℚ ℂ) ↔
    B.map (algebraMap ℚ ℚ_[p]) * (X.rhoAdic p σ).val =
      (Y.rhoAdic p σ).val * B.map (algebraMap ℚ ℚ_[p]) := by
  rw [← hx.map_rhoAdic, ← hy.map_rhoAdic,
    ← (Matrix.map_injective (stdEmb p).injective).eq_iff]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map,
    show stdEmb p ∘ algebraMap ℚ _ = algebraMap ℚ ℂ from funext (map_ratCast _)]
  rfl




end OAI.NumberTheory.Transcendence.Groups.RSys
