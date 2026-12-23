module

public import Problem26.LayerTop
public import Problem26.LemmaA
public import Problem26.ThmZ.Main
public import Problem26.Thimble.AllBridge
public import Problem26.S4.Bridge

/-!
# The final theorem

`Problem26.problem26 : Problem26` is Gasull's Problem 26 for every number of variables (paper,
Corollary 1.3; the trivial case `n = 0` is included). It is put together in three steps:

* `problem26_of_thimbleCurrent'`: `Problem26` from `ThimbleCurrent n`, `n ≥ 1`. It supplies Lemma A
  (`LemmaAProof.lemmaA`) and Theorem Z (`ThmZ.zGen_mathlib`) to `problem26_of_thimbleCurrent` of
  `Problem26.LayerTop`.
* `problem26_of_S4`: `Problem26` from `S4Stokes n`, `n ≥ 1`, by `Thimble.thimbleCurrent_of_S4`.
* `problem26`: the Stokes statement is `S4.s4Stokes`.

`problem26_of_monoUnit_thimbleCurrent` is a variant which takes the one-chart lemma `ThmZ.MonoUnit`
(proved as `ThmZ.monoUnit`) as a hypothesis. It is not used in the proof of `problem26`.
-/

@[expose] public section

namespace Problem26

theorem problem26_of_monoUnit_thimbleCurrent (hM : ∀ N, ThmZ.MonoUnit N)
    (hT : ∀ n, 1 ≤ n → ThimbleCurrent n) : Problem26 :=
  problem26_of_thimbleCurrent (fun n _ => LemmaAProof.lemmaA n)
    (ThmZ.zGen_mathlib_of_monoUnit hM) hT

end Problem26

#print axioms Problem26.problem26_of_monoUnit_thimbleCurrent

namespace Problem26

/-- Problem 26 for all `n` from `ThimbleCurrent` alone. -/
theorem problem26_of_thimbleCurrent' (hT : ∀ n, 1 ≤ n → ThimbleCurrent n) : Problem26 :=
  problem26_of_thimbleCurrent (fun n _ => LemmaAProof.lemmaA n) ThmZ.zGen_mathlib hT

end Problem26

#print axioms Problem26.ThmZ.zGen_mathlib
#print axioms Problem26.problem26_of_thimbleCurrent'

namespace Problem26

/-- Problem 26 for all `n` from the semialgebraic Stokes statement `S4Stokes` alone. -/
theorem problem26_of_S4 (h4 : ∀ n, 1 ≤ n → Thimble.S4Stokes n) : Problem26 :=
  problem26_of_thimbleCurrent' fun n hn => Thimble.thimbleCurrent_of_S4 (h4 n hn)

end Problem26

#print axioms Problem26.problem26_of_S4

namespace Problem26

/-- **Gasull's Problem 26, all `n`.** If a complex polynomial `f` in `n` variables has
`∫_{[0,1]^n} f^m = 0` for every `m ≥ 1`, then `f = 0`. -/
theorem problem26 : Problem26 :=
  problem26_of_S4 fun n _ => S4.s4Stokes n

end Problem26

#print axioms Problem26.problem26
