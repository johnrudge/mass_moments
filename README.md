# Semialgebraic functions with vanishing moments and the number π, in Lean

This repository proves, in Lean 4 with Mathlib, the results of the paper *Semialgebraic functions
with vanishing moments and the number π*. Its main result is the **mass theorem**:

> Let `μ` be a complex measure given by integrable semialgebraic densities, and `f` a complex
> semialgebraic function, all with coefficients in a real closed field `k ⊆ ℝ`. If
> `∫ f^m dμ = 0` for all large `m`, then `μ({f ≠ 0})` is `π` times a period over `k`.

```lean
theorem MassMoments.mass_theorem (k : IntermediateField ℚ ℝ) [IsRealClosed k] (P : SemialgPair k)
    (h : ∃ m₀, ∀ m ≥ m₀, P.moment m = 0) :
    PiPeriod k (P.mass {0}ᶜ) ∧ (∀ a ≠ 0, PiPeriod k (P.mass {a})) ∧
      ∀ j ≥ 1, PiPeriod k (P.moment j)
```

For the real algebraic numbers, `1/π` is not a period, by a theorem which is also proved here (in
`OAI/`). So a non-zero algebraic mass excludes vanishing moments. The proofs use only the axioms
`propext`, `Classical.choice` and `Quot.sound` and contain no `sorry`.

## Headline theorems

`Challenge.lean` states eight theorems, in the namespace `MassMoments`:

| theorem | paper | content |
|---|---|---|
| `mass_theorem` | 1.2 | the mass theorem |
| `moments_ne_zero_of_algebraic_mass` | 1.3 | over the real algebraic numbers, a non-zero algebraic mass of `{f ≠ 0}` excludes eventually vanishing moments |
| `principal_parts` | 1.4 | principal parts of rational Cauchy transforms |
| `mass_theorem_sharp` | 1.5 | every element of `π 𝒫_k` occurs |
| `algebraic_generating_function` | 1.6 | over the real algebraic numbers, algebraic moments with an algebraic generating function are finite exponential sums |
| `catalan_not_moments` | 1.7 (i) | the Catalan numbers are not the moments of any semialgebraic pair over the real algebraic numbers |
| `growth_dichotomy` | 1.8 | `limsup \|M_m\|^(1/m)` lies in `k`, and it is `0` only if the moments vanish for all large `m` (a positive value below 1 means exponential decay) |
| `polynomial_moments` | 1.9 | polynomials with complex coefficients on cubes |

The other results of the paper are listed, with its numbering, in `SemialgMoments/Paper.lean`.

## Paper

The paper is the Hexagon preprint [hexagon:2612.06468](https://hexagonmath.org/2612.06468). Its
LaTeX source is in `paper/`. Its Appendix A describes the formalisation, says what
is not formalised, and lists the places where the formal proof differs. The paper builds on

> J. F. Rudge, *Polynomials with vanishing moments on the unit cube*, Hexagon preprint
> [hexagon:2612.02783](https://hexagonmath.org/2612.02783) (2026),

whose formalisation is <https://github.com/johnrudge/cube_moments>. In docstrings, "paper" is the
paper in `paper/`, and "cube paper" is the preprint above.

## Trust base

* `Challenge.lean` holds the statements and the definitions they need: semialgebraic sets, functions
  and pairs, moments, masses, the ring of periods, principal parts and growth rates. It imports only
  Mathlib, and its proofs are `sorry`, as Palomar requires.
* `Solution.lean` repeats the definitions and statements and proves them. `comparator.json` asks
  `lake comparator` to check that they are identical and that only the three standard axioms are used.
* Everything else is proof, which Lean's kernel and Palomar's independent kernels check.

The formalisation is registered with Palomar as
[PALOMAR-2026-12-24-000069](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000069).

## Structure

| path | content |
|---|---|
| `Challenge.lean`, `Solution.lean`, `comparator.json` | Comparator challenge and solution |
| `SemialgMoments/` | the proofs (original to this project) |
| `SemialgMoments/Paper.lean` | index of the results, with the numbering of the paper |
| `SemialgMoments/K/` | the theory over a real closed field `k ⊆ ℝ`; final statements in `K/Main.lean` |
| `SemialgMoments/R/` | the geometric part over `ℝ` |
| `SemialgMoments/*.lean` | real algebraic coefficients, polynomials, matrices, factorial moments; `Main.lean` |
| `SemialgMoments/New/` | Catalan numbers, lower bounds, finite determination, weights, families |
| `Problem26/` | copied from `cube_moments` (see `VENDORED.md`) |
| `OAI/` | vendored, modified subset of the OpenAI mathematics library (Apache-2.0, see `VENDORED.md`) |

Not formalised: Remark 9.6 of the paper. Conditional on the prime number theorem, which is not in
Mathlib: the constant `e` in the remark after Theorem 7.2 (`Paper.thm_7_2_remark_e`).

## Building

```sh
lake exe cache get
lake build
```

The toolchain is `leanprover/lean4:v4.35.0-rc2` (see `lean-toolchain`). Mathlib is the only
dependency. Most of the time goes into `OAI/`, about 8 CPU-hours. To run Palomar's check locally, use
the PalomarTemplate script `scripts/verify-comparator.sh`, which needs `bwrap`.
