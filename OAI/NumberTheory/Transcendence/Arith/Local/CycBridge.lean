module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Shared.ModCyc

/-! # Compatibility of the finite, adelic and p-adic cyclotomic characters -/

public section

namespace OAI.NumberTheory.Transcendence.Arith.Local

lemma cycQ_toZModPow (p : ℕ) [Fact p.Prime] (g : GQ) (n : ℕ) :
    PadicInt.toZModPow n (cycQ p g).val = (modCyc (p^n) g).val := by
  rw [modCyc_apply]
  exact cyclotomicCharacter.toZModPow ..



end OAI.NumberTheory.Transcendence.Arith.Local
