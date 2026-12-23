module

public import Problem26.Main
public import Problem26.LayerA
public import Problem26.LayerC1

/-!
# Problem 26 from `LemmaA`, `ZGen` and `ThimbleCurrent`

The hypotheses are discharged in `Problem26.Final`.

```
R_KZ n           ⇐ LemmaA n ∧ ThimbleMellin n        (Route.R_KZ_of_route)
ThimbleMellin n  ⇐ LemmaA n ∧ SectorRep n ∧ ZGen      (LayerA.thimbleMellin_of_sectorRep)
SectorRep n      ⇐ ThimbleCurrent n                   (LayerC1.sectorRep_of_thimbleCurrent)
Problem26        ⇐ ∀ n ≥ 1, R_KZ n                    (problem26_of_R_KZ_pos; OAI UnitsResult)
```

Must be a `module` file (it imports the OAI PeriodComparison closure through `Problem26.Main`).
-/

@[expose] public section

namespace Problem26

/-- `Problem26` from `LemmaA`, `ZGen` and `SectorRep`. -/
theorem problem26_of_sectorRep (hA : ∀ n, 1 ≤ n → LemmaA n) (hZ : ZGen)
    (hS : ∀ n, 1 ≤ n → SectorRep n) : Problem26 :=
  problem26_of_R_KZ_pos fun n hn =>
    Route.R_KZ_of_route ⟨hA n hn, LayerA.thimbleMellin_of_sectorRep (hA n hn) (hS n hn) hZ⟩

/-- **`Problem26` from `LemmaA`, `ZGen` and `ThimbleCurrent`** (Layers A and C1). -/
theorem problem26_of_thimbleCurrent (hA : ∀ n, 1 ≤ n → LemmaA n) (hZ : ZGen)
    (hT : ∀ n, 1 ≤ n → ThimbleCurrent n) : Problem26 :=
  problem26_of_sectorRep hA hZ fun n hn => LayerC1.sectorRep_of_thimbleCurrent (hT n hn)

end Problem26

end

#print axioms Problem26.LayerA.thimbleMellin_of_sectorRep
#print axioms Problem26.LayerC1.sectorRep_of_thimbleCurrent
#print axioms Problem26.problem26_of_sectorRep
#print axioms Problem26.problem26_of_thimbleCurrent
