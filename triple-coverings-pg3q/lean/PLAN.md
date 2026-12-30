# Lean 4 formalization of Theorem 1.1: plan

Source: *Two families of triple covering numbers from PG(3,q)*, version 2.1, DOI 10.5281/zenodo.25752958, Sections 3 and 4.
Author: Luiz Bizzio. The plan and the Lean code are written by an AI system (Claude Opus 5.6, Anthropic).
The Lean repositories of James Sealtiel were not opened for this plan.

**This is the plan of stage 1, written before the proof. For the result see `PROGRESS.md`.**

## Goal

`TripleCoverings.lower_bound` in `TripleCoverings/Statement.lean`: the lower bound of Theorem 1.1 for every integer q >= 3.
Not part of this goal: equality for prime powers, Theorem 1.2.

## Representation

- Points: a finite type `X`. Blocks: a `Finset (Finset X)`. A block is its own index, so no index set is needed.
- The note allows repeated blocks and blocks with at most k points. Both variants follow from the statement: remove repetitions, and enlarge small blocks to k points.
- The proof is by contradiction, as in the note: assume at most b = q^3+q^2+q blocks.
- Sums over pairs become sums over ordered pairs `x ≠ y`, or over `Finset.powersetCard 2`. To decide at step 3. The charging needs unordered pairs.
- Final inequalities over the rationals, multiplied by q, because K_f contains 2/q.

## Lemmas, in order

| Step | Content | Place in the note | Difficulty |
|---|---|---|---|
| 1 | Pair in at least q+1 blocks; point in at least r = q^2+q+1; exactly b blocks; every point in exactly r | Lemma 3.1 | medium |
| 2 | Budgets: sums of f_xy over y, sums of g_pz over z, F = vq/2 | Lemma 3.1, (budgets) | easy |
| 3 | Double counts of points, pairs and triples in two blocks | Section 4.1 | medium |
| 4 | Polynomial inequality s(s-q)(s-q-1) >= 0, with the equality cases; inequality (one) | Section 4.1 | easy |
| 5 | Tight pair: common set has at most q+1 points; core gives H = A | Section 4.2 | medium |
| 6 | Tight pair without core: H <= A-(q-1) | Lemma 4.1 | medium |
| 7 | Four facts about cores | Lemma 4.2 | medium |
| 8 | Charging, inequality (two), J <= B or 2B | Section 4.3 | **hard** |
| 9 | Five local cases for a positive pair | Section 4.4 | **hard** |
| 10 | Conclusion for q >= 4 | Section 4.5 | easy |
| 11 | Conclusion for q = 3 (equality in every step) | Section 4.5 | medium |

## Hard places

1. **Charging (step 8).** One positive pair is chosen in each core. In Lean: a choice function on the finite set of cores, and an exchange of the order of summation.
2. **Outside pair with f = 1 (step 9).** When at least q-2 points lie in all blocks through p, the proof builds a new core and gets a contradiction. This is the most delicate argument.
3. **Inside pair with f = 1 (step 9).** The exact value of H uses the q+2 blocks through p, split into the core and one extra block.
4. **Equality for q = 3 (step 11).** The local bounds must be stated with their strictness from the start, otherwise step 9 must be done twice.
5. **Subtraction and halves.** The note uses binomial coefficients and halves. Natural-number subtraction would hide errors, so f, g and the sums are integers or rationals.

## Possible difference from the note

Lemma 4.1 is proved in the note by moving units in a list. A direct inequality is easier in Lean.
Let n <= q-2 entries equal q. The other entries lie in [0, q-1] and sum to q(q-1-n).
For n >= 1 this sum is not a multiple of q-1, so one entry g has 0 < g < q-1, and it gives (q-1)g - g^2 >= q-2. For n = 0 the bound g^2 <= (q-1)g is enough.
Same statement, other proof. It will be reported if it is used.

## Reading of the proof before coding

An AI reading of Sections 3 and 4 found no false step and no missing hypothesis. This is not a formal check.
The constants of Section 4 (B, R, K_f, P(2), P(q) and the margins) agree with exact arithmetic for 3 <= q < 60. For all q they will be proved in Lean.

## Rules for stage 2

- The statement does not change. A false or unclear step is reported.
- No `sorry`, no new axiom, no `native_decide`. Only `propext`, `Classical.choice` and `Quot.sound`.
- Builds use at most 8 of the 16 threads (`LEAN_NUM_THREADS=8`).
- Versions: Lean 4.37.1, Mathlib v4.37.1, commits in `lake-manifest.json`.
