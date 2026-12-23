# What was checked

## Formal statements

The [model](JL01/Defs.lean) and [targets](JL01/Targets.lean) are separate from the construction. The [main theorem](JL01/Main.lean) proves all four targets. Three separate results in [Small.lean](JL01/Small.lean) determine the minima at field sizes 4, 5 and 6. They use rules different from the general construction.

On Linux the Lean 4.37.0 source was rebuilt from the pinned dependency revisions using local paths for the downloaded sources. The package keeps the original git-based manifest. The checks below concern the mathematical sources, which are unchanged in this distribution.

| Check | Scope | Result |
|---|---|---|
| Build and declaration audit | Import-only root and 25 submodules | 904 declarations including 675 theorems, zero new axioms |
| leanchecker | Actual module names compared with the source file list | All 25 submodules replayed once in the final successful set |
| nanoda | Closure of JL01.main, the three small optima and both six-team example vectors | 12,641 declarations accepted |
| Python arithmetic | All labeled tournaments through n = 6, plus the special rules at n = 4, 5, 6 | Passed |
| Additional seven-team enumeration | General rule at D = 42 | 2,097,152 tournaments, 44,040,192 directed flips and 12,582,912 adjacent label swaps passed |

The allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. Several parallel jobs were terminated during reproduction. Retrying sequentially succeeded without changing the proofs. For limited memory, see [the sequential procedure](scripts/portable.sh).

## Numerical scope

The [seven-team script](scripts/seven.py) uses the same Python evaluator as the smaller direct tests. It checks both orientations of the original incentive inequality and verifies anonymity using adjacent transpositions, which generate all permutations. It was run on macOS with Python 3.12. The machine held seven columns of one-byte masses. This test gives no lower bound on the optimal denominator for seven teams.

The Python tests supplement the Lean proof. Their output is never assumed by a theorem. The Lean checks verify the encoded statements. Interpretation, novelty and peer review require separate assessment.
