# A sharp denominator bound under the 3/2 condition

Jaewoo Lee · 26 December 2026 · Supplement to the denominator result

**For every positive integer n, a common denominator of 6n suffices.** The
constant 6 is sharp. For every integer t ≥ 0, the least denominator at
n = 271 + 30t is exactly 6n. In particular, 271 teams require 1,626.

## Rebuild the Lean proof

With Git and the Lean toolchain manager elan installed, open a terminal
in the extracted `tournament-pair-bound` directory. The first build needs
network access for Lean 4.37.0 and the dependencies pinned in
`lake-manifest.json`, including mathlib v4.37.0. Keep that manifest in place.

```sh
lean --version
lake exe cache get
LEAN_NUM_THREADS=1 lake build JR05 Bridge JR05.AuditPlus
lake env lean JR05/AuditPlus.lean
lake env lean Spec.lean
lake env lean Bridge.lean
lake env lean ProofCheck.lean
```

The cache command speeds up the mathlib build and can be skipped. The
single-thread setting limits memory use. The three commands preceding the final check print
the axioms of 17 declarations. Each list should contain only
`propext`, `Classical.choice` and `Quot.sound`. The final command repeats the seven main checks. The original reference output is in
`Axioms.txt`. To check the files before building, run
`shasum -a 256 -c SHA256SUMS.txt` on macOS or
`sha256sum -c SHA256SUMS.txt` on Linux.

## What to check first

1. [Spec.lean](Spec.lean) gives a separate statement, `V01.Feasible`,
   with probabilities written as natural-number multiples of 1/D.
   `V01.spec` proves it equivalent to the construction's definition.
2. [Bridge.lean](Bridge.lean) states the result in those terms.
   `V01.all_sizes` proves feasibility and `V01.exact_subsequence` proves
   minimality on the progression above.
3. [JR05/MainPlus.lean](JR05/MainPlus.lean) contains the original theorems
   `JR05.six_mul_mem_plus` and `JR05.DstarPlus_eq`. The best universal
   integer multiplier, the maximum of the minimum denominator divided by n,
   and the limit superior of that ratio are all 6.
4. [JR05/AuditPlus.lean](JR05/AuditPlus.lean) spells out the existence
   theorem in full, including every constraint on the rule.

## Question and proof

For fixed n, one rule must work on every round-robin tournament with no
draws. It assigns nonnegative probabilities summing to one, gives an
undefeated team probability one, respects relabeling, and satisfies
monotonicity and 2-NM₁. Each probability must be an integer multiple of
1/D. Different team counts may use different rules.

Reverse just the match between i and j. Write s and s′ for the sum of
their probabilities before and after. The extra condition is

    2s′ ≤ 3s    and    2s ≤ 3s′.

This also covers zero sums. See [JL01/Defs.lean](JL01/Defs.lean) and
[JR05/DefsPlus.lean](JR05/DefsPlus.lean).

The construction keeps the 30 local configurations of the earlier
rule and changes their integer allocations. For n = 4t + q, each
allocation is affine in t for fixed q. The finite check covers the
first admissible t and the slopes. [JR05/UpperPlus.lean](JR05/UpperPlus.lean)
shows why this covers every tournament and every single-match reversal.
The four `JR05/KernP*.lean` modules use Lean kernel evaluation.
Any rule satisfying the extra condition still satisfies the earlier
conditions, so [JL01/Lower.lean](JL01/Lower.lean) supplies the lower
bound. Determining the minimum for every n is a separate question.

## Six-team example

Number the teams 0 through 5. Their respective sets of opponents who
beat them are {3,4,5}, {0}, {0,1}, {1,2}, {1,2,3}, {1,2,3,4}.
Reverse the win of team 2 over team 3. All entries below have denominator 36.

| Rule | Before | After | Sum for teams 2 and 3 |
| --- | --- | --- | --- |
| Earlier | (15,16,2,1,1,1) | (12,19,0,5,0,0) | 3 → 5 |
| New | (12,16,3,3,1,1) | (10,21,0,5,0,0) | 6 → 5 |

The earlier ratio was 5/3. With the new rule the larger of the two
directional ratios is 6/5. The new rows are S16 and S03.

## Reading the table

Give all 6n units to an undefeated team if there is one. Otherwise, take
as core teams those with one or two losses. Name them and all opponents
who beat at least one of them. In [tableBplus.txt](tableBplus.txt) each
row gives the row label, the mass c for each unnamed team, the named
positions, and their masses in the same order. Positions start at zero.
For example, `C:1,3` describes a core team that lost only to positions
1 and 3. An `X` is a named team outside the core. In `4t+[7,9,8,10]`,
add the entry at index q to 4t, where q is the remainder modulo 4.
Divide each mass by 6n.

[JR05/TabB.lean](JR05/TabB.lean) contains the table used in the proof.
The two text tables are for inspection only. The compact copy in
`tabB.txt` starts with the period and number of rows. Each subsequent
line gives the key, c and the number of distinct roles, followed by one
six-tuple per role (identifier, slope and four offsets).

## Background

Thanks to Adam Benenson for suggesting the question and pointing out
the failure patterns in the earlier rule. See his
[paper](https://doi.org/10.5281/zenodo.25224237) and the
[earlier denominator result](https://github.com/jaewoolee013/tournament-denominators/releases/tag/v1.0.0).
The required earlier proof modules are included here. Claude and GPT
were used extensively for the search, formalization and verification.

This supplement is limited to the pair bound. The accompanying Lean files are the proof source. No peer review or priority determination is claimed.
