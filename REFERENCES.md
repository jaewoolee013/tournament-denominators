# Sources and attribution

The question here is how small a common denominator can be for one anonymous rule per field size. Only the colluding pair’s head-to-head match can change. The comparison below separates feasibility from the minimum over rules.

## 1. Model and existence question

David Pennock, Ariel Schvartzman and Eric Xue (2024). [*Toward Fair and Strategyproof Tournament Rules for Tournaments with Partially Transferable Utilities*](https://arxiv.org/abs/2408.10346). See [Definitions 7 and 10 and Conjecture 1](https://arxiv.org/pdf/2408.10346).

Their work introduces the incentive model and asks about existence at the threshold λ = 1. Our formal definition fixes every other match when the two teams reverse their result. We impose anonymity, Condorcet consistency and monotonicity throughout.

## 2. Random deletion and top-cycle support

Adam Benenson (2026). *Random deletion and the limits of collusion in round-robin tournaments*. Zenodo preprint, version 1.0.0, 15 December 2026. [doi.org/10.5281/zenodo.25224237](https://doi.org/10.5281/zenodo.25224237).

See the [Lean formalization](https://github.com/abenenson/tournament-collusion) and its [Grid](https://github.com/abenenson/tournament-collusion/blob/main/TournamentCollusion/Grid.lean) and [OrbitGrid](https://github.com/abenenson/tournament-collusion/blob/main/TournamentCollusion/OrbitGrid.lean) modules.

Random deletion settles the existence question. It also has top-cycle support and a separate factor of 3/2 on the pair's combined winning probability. The least-common-multiple obstruction for anonymous top-cycle-consistent rules uses a support restriction our optimization omits. Our 6n construction can put positive mass outside the top cycle. The example in [Examples.lean](JL01/Examples.lean) also shows why one must specify which incentive bound is being optimized.

## 3. A prior linear construction

Boundless Research Team (21 December 2026). [*A Condorcet-Consistent, Monotone, and Pairwise Non-Manipulable Tournament Rule with Selfishness Parameter One for Every Tournament Size*](https://github.com/BoundlessResearch/OpenProblems/blob/2b3429308194236845c91fe4fafbd038af2f0b33/preprints/CS-J-MECH-0051-Condorcet-Consistent-Monotone-Pairwise-Non-Manipulable-Tournament-Rule-December-21-2026/build/source/main.tex). CS-J-MECH-0051. The manuscript credits [ShaoweiWangGZHU](https://github.com/ShaoweiWangGZHU) for the solution, including the construction and proof, and identifies the pre-existing platform formalization separately. See [pull request 88](https://github.com/BoundlessResearch/OpenProblems/pull/88).

The displayed denominator is 21996 + 7332 max(n − 3, 0), or 7332n for n ≥ 3. That expression need not be in lowest terms. It already gives a linear upper bound.

## Contribution of this note

The new question considered here is optimality across admissible rules. We give one rule at denominator 6n for every positive n. For infinitely many n, every feasible denominator is at least 6n. These two statements together determine the sharp uniform constant and the limit superior. They leave open which additional guarantees can be retained at that denominator. This comparison makes no claim of priority, endorsement or collaboration.
