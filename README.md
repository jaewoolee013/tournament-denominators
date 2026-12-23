# A sharp denominator bound for tournament rules

Working draft v1 • 23 December 2026 • Jaewoo Lee • Citation updated 24 December 2026.

[One-page note and full coefficient table](J-Optimal-Denominator-v1.pdf) · [Prior work and credit](REFERENCES.md) · [Verification record](VERIFICATION.md) · [How to cite](CITATION.cff)

**Six tickets per team suffice as a total budget.** In a field of n teams, assign the 6n tickets according to the tournament and draw one ticket uniformly. Some teams can receive none. At n = 271 every admissible rule needs at least 1,626 tickets. For n = 6 the optimum is just 12.

## Setting

For each n ≥ 1, choose one rule for all labeled tournaments on n teams. Require nonnegative probabilities summing to 1, Condorcet consistency, monotonicity under a single match flip, anonymity under all permutations and two-way 2-NM₁. If i beats j, write x for i’s loss of probability when that edge is reversed and y for j’s gain. The last incentive condition, together with monotonicity, is equivalent to x ≤ 2y and y ≤ 2x. Every other match is fixed throughout.

A positive integer D is feasible if the same rule assigns integer multiples of 1/D to every team in every tournament at that n. Let D*(n) denote the minimum feasible D. Feasibility of D is stronger than a statement that the minimum is at most D.

## Results and where to check them

- `JL01/Defs.lean` fixes the model. `JL01/Targets.lean` gives the four propositions proved by `JL01.main` in `JL01/Main.lean`.
- Every n admits D = 6n. For n = 30t + 271 with t a nonnegative integer, every feasible D is at least 6n. Thus D*(271) = 1626.
- The maximum and limit superior of D*(n)/n are 6. The least positive integer k with kn feasible at every n is 6.
- `JL01/Small.lean` proves D*(4) = 6, D*(5) = 15 and D*(6) = 12 using dedicated constructions and separate lower bounds. The general rule need not be optimal at these n.
- `JL01/Examples.lean` checks the six-team example. The claims above do not determine D*(n) for every n and make no assertion that the ratio converges.

## Construction and proof guide

The one-page note includes the complete coefficient table. See `JL01/Rule.lean` for the invariant sums, `JL01/Check.lean` for every entry, and `scripts/check.py` for integer evaluation from lists of losses. An undefeated team wins. Otherwise only teams with one or two losses and teams that beat them need an individual entry. The rest get the row's common mass. The sums use no tie-breaking order.

For the upper bound, a set of m teams with at most two losses has m(m−1)/2 ≤ 2m, hence m ≤ 5. A picture records a match, the other low-loss teams and their relevant opponents. `JL01/Upper.lean` proves that every real match is covered. For each residue modulo 3, the tests check an affine expression at the first permissible point and check its slope. The kernel verifies the finite cases in four modules. The proof of coverage is essential.

For the lower bound, a dominant triangle forces 3 to divide D, while rotation of an odd tournament forces n to divide D. On the progression in the theorem the only possible value below 6n is 3n. In a stack of circular blocks of sizes 5, 5 and n−10, let a,b,c be masses per team. Then 5a+5b+(n−10)c = 3n. Since 5 does not divide n, c is congruent to 3 modulo 5. Nonnegativity forces c ≤ 3, hence a+b = 6. The first five teams dominate the others. The explicit flip inequalities in `JL01/Lower.lean` force 135a ≥ D, a contradiction since D ≥ 813.

## Comparison

See the [annotated references](REFERENCES.md) for the original question, the prior existence theorem and a prior linear construction.

The one-match convention follows the prose of [Pennock, Schvartzman and Xue, Definitions 7 and 10](https://arxiv.org/abs/2408.10346). [Benenson’s random deletion rule](https://doi.org/10.5281/zenodo.25224237) resolves the existence question and also guarantees top-cycle consistency and a 3/2 bound on the pair's combined probability ratio. The present optimization does not impose these extra restrictions. A circular seven-team tournament dominating an eighth team gives that last team 1/8 under the general rule. The example in `JL01/Examples.lean` has a pair sum changing from 3/36 to 5/36. Neither example proves impossibility for other rules. The grid result for anonymous top-cycle-consistent rules addresses a different class.

The [Boundless Research report, CS-J-MECH-0051](https://github.com/BoundlessResearch/OpenProblems/blob/2b3429308194236845c91fe4fafbd038af2f0b33/preprints/CS-J-MECH-0051-Condorcet-Consistent-Monotone-Pairwise-Non-Manipulable-Tournament-Rule-December-21-2026/build/source/main.tex) credits [ShaoweiWangGZHU](https://github.com/BoundlessResearch/OpenProblems/pull/88) for the solution and displays a denominator of 7332n for n ≥ 3. This figure describes its construction and need not be reduced. The contribution claimed here concerns the uniform optimum across the specified class of rules. Priority and peer review remain separate questions.

## Reproduction

Use the official Lean 4.37.0 distribution, its Lake tool and the pinned dependencies in `lake-manifest.json`. Use Python 3.10+ for the optional independent checks. A first build needs network access for the locked dependencies or an existing local copy. A mathlib cache is optional. Only the Lean source and these dependencies enter the proof. No solver, generated search log or Python check is a hypothesis.

```sh
lake build JL01
lake env lean scripts/AuditAll.lean
python3 scripts/replay.py replay --built
```

The last command expects leanchecker, leanexport and nanoda_bin on PATH. It checks the exact module list including the root, validates the import-only root, replays the 25 individual submodules, and checks an export rooted at the combined theorem, three small optima and the two example vectors. The only permitted axioms are propext, Classical.choice and Quot.sound. The export can be large. Supply a fresh output directory. On memory-constrained machines use `bash scripts/portable.sh` in place of the commands above to stagger the expensive modules. The formal replay was performed on Linux. The Python tests also ran on macOS.

The following tests require only the Python standard library. Run without optimization.

```sh
python3 scripts/check.py
python3 scripts/local.py
python3 scripts/exclude.py
python3 scripts/seven.py
```

They test the actual vectors and every labeled flip up to six teams, enumerate local patterns by partitioning external losses, and use constraint propagation to exclude small denominators. Surviving constraint propagation alone does not prove existence. The last command additionally checks every labeled seven-team tournament for the uniform rule. The Python tests are cross-checks.

## Acknowledgment

I thank Adam Benenson for suggesting the optimal denominator question and for pointing out that, for odd n > 1 with 3 ∤ n, every feasible denominator is divisible by 3n.

## Contributions and status

Jaewoo Lee selected the problem, set the objectives and directed the research. Claude developed the construction, proofs and primary Lean implementation. GPT coordinated the work, reviewed the source, reproduced the build, wrote additional checkers and assisted with exposition. This is an AI-assisted working draft. No endorsement, institutional affiliation or peer review is implied. The source retains internal theorem identifiers. The search scripts referenced in comments are unnecessary for verification.
