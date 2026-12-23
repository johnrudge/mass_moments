# Vendored code

`OAI/` and `Problem26/` are copied without change from
<https://github.com/johnrudge/cube_moments>, commit `9e5fae212e1e0c2dc6280e8a5addb56c0b70ffc4`, the
formalisation of the companion paper *Polynomials with vanishing moments on the unit cube*
(Apache License 2.0). They are copied rather than required as a Lake dependency because Palomar
does not accept a repository whose modules `Challenge` and `Solution` also exist in a dependency.

`Problem26/` is original work of that project. `OAI/` is third-party code, which that project
modified. The rest of this file is its description of the modifications.

## `OAI/`

The directory `OAI/` holds files copied from the OpenAI mathematics repository
<https://github.com/openai/math>, directory `lean/OAI/`, at commit
`0a7d702ba75db81ba09de7600adeefcd637588c1` (2026-12-12). That code is distributed under the
Apache License, Version 2.0. `LICENSE` is the Apache-2.0 text, the same as the upstream
repository's `lean/LICENSE`. Copyright for those files remains with their original authors.

**The vendored files are modified** (Apache-2.0 §4(b)):

* **Module selection.** Only the 2788 modules needed to elaborate `Problem26.problem26` are
  included: modules containing a declaration in its dependency closure, plus modules that provide
  tactics, notation or instances used there.
* **Declaration trimming.** Inside the included files, declarations that the proof does not use and
  that depend on omitted modules are deleted (217 files). So are the `variable` / `open` /
  `attribute` commands and examples that mention them. Every remaining declaration is unchanged.
* **Import rewriting.** Imports of omitted modules are replaced by their nearest included ancestors.
  Some `public import`s of Mathlib modules are added where Mathlib's import structure changed.
* **Port fixes** for Lean `v4.35.0-rc2` / Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`
  (upstream targets Lean `v4.34.1` with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`):
  * `Arith/Place/Defs`, `Arith/Place/Value`
  * `Deep/PBC/Stone`, `Deep/Tray/PDFil`
  * `Groups/Torus/Split`
  * `MumfordTate/Refine/Sign`
  * `Curves/RCost/Height` (instance-search heartbeat option)
* **Performance re-proofs.** These files were re-proved to cut elaboration time and memory. Statements
  of declarations used by other modules are unchanged; some internal helper lemmas changed or were
  added. All paths are below `OAI/NumberTheory/Transcendence/`:
  * `Deep/Absolute/{PPBatch, PPModel, PPOmegaAction, PPProjective, WeaveEt, UnitComparison}`
  * `Deep/Artin/Cross`
  * `Deep/Frob/{Evaluation, RelayEval, Special}`
  * `Deep/Relative/{ChartModel, Reflect}`
  * `Geo/Deligne/{AlgHodge, MixedLog}`, `Geo/Katz/Fiber`, `Geo/Log/DR`
  * `MumfordTate/M/MarkMarkerSpread`
* **Kernel-replay fixes.** Palomar re-checks the whole proof with every definition body visible.
  The module system hides some bodies during an ordinary build, and in these files exposing them made
  some declarations very expensive (minutes, or more than 32 GiB) to re-check. Paths below
  `OAI/NumberTheory/Transcendence/`:
  * Hidden definitions made opaque to the kernel with Mathlib's `irreducible_def` (names and types
    unchanged; importing modules could never see these bodies anyway): `Geo/Cx/Basic`,
    `Deep/Fontaine/{BC, BD}`, `Deep/Absolute/Tensor`. In `Deep/Et/Square` a proof is wrapped in an
    `opaque` witness. New `*_unfold` equation lemmas and a few transport helpers are added.
  * Proof-only changes that avoid mixing two instances of `Fact (Nat.Prime p)` in one proof:
    `Arith/Local/KW`, `MumfordTate/F/Boundary`, `MumfordTate/M/{SkeletonB, CrystalSkeletonF}`,
    `MumfordTate/Realization/SysDeRham`, `Deep/Lisse/CellMatrices`.
* **NanoDa fixes.** The independent checker NanoDa does not compare the arguments of `abbrev`-headed
  terms, so proofs that mix two definitionally equal forms of one object cost it minutes and up to
  36 GB each. These files were changed so that the whole proof checks within 19 GiB; types of existing
  declarations are unchanged. Paths below `OAI/NumberTheory/Transcendence/`:
  * Proofs rewritten, with small helper definitions and lemmas added:
    `Deep/Absolute/{ComparisonProof, PPBatch, WeaveEt}`, `Deep/Leading/{Reduction, Scalar, Strengthening}`,
    `Deep/Lisse/{BaseTransport, CellArch, CellMatrices}`, `Deep/Relative/{Lens, Match, Reflect}`,
    `MumfordTate/M/EtFormula`, `MumfordTate/Realization/{PPeriodCross, PPeriodFormula, SysTheory}`.
  * Definition bodies replaced by definitionally equal ones: `Pool.Reflects` and `Pool.Notes`
    (`Deep/Relative`), the additive monoid of `A.Lim` (`Deep/ATower`), `Theory.obj` and `Theory.map`
    (`Geo/Log/Space`), and fields of `Frame.transport` (`Deep/Lisse`).
  * `etTowerX`, `ETZX`, `ETX`, `etTower`, `ETZ` and `ET` in `Deep/Et/Adic` are `@[reducible] def`
    instead of `abbrev`.

Module paths and declaration names are unchanged. `SemialgMoments/`, `Challenge.lean`
and `Solution.lean` are original work of this project.
