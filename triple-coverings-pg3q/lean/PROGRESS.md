# Progress

"Proved" means: Lean accepts it, without `sorry`. Axioms everywhere: `propext`, `Classical.choice`, `Quot.sound`.
Source: *Two families of triple covering numbers from PG(3,q)*, version 2.1, DOI 10.5281/zenodo.25752958.

**Result: Theorems 1.1 and 1.2 are proved, lower bound for every integer q >= 3 and equality for prime powers q >= 3.**

| Statement | Lean name | File |
|---|---|---|
| Theorem 1.1, lower bound | `lower_bound` | `Statement.lean` |
| Theorem 1.2, lower bound | `lower_bound_two` | `Statement2.lean` |
| Definition of C(v,k,t) | `IsCovering`, `coveringSizes`, `coveringNumber` | `CoveringNumber.lean` |
| Theorem 1.1, smallest number of blocks | `isLeast_one`, `coveringNumber_one` | `Theorems.lean` |
| Theorem 1.2, smallest number of blocks | `isLeast_two`, `coveringNumber_two` | `Theorems.lean` |
| C(36,12,3) = C(39,13,3) = 40 | `coveringNumber_36_12`, `coveringNumber_39_13` | `Theorems.lean` |
| C(80,20,3) = C(84,21,3) = 85 | `coveringNumber_80_20`, `coveringNumber_84_21` | `Theorems.lean` |
| Repeated blocks | `lower_bound_repeated`, `lower_bound_two_repeated` | `Variants.lean` |
| Blocks with at most k points | `lower_bound_at_most`, `lower_bound_two_at_most` | `Variants.lean` |
| Both variants together | `lower_bound_family`, `lower_bound_two_family` | `Variants.lean` |

No step of the note was false, and no extra hypothesis was needed.

## Stage 2: lower bound of Theorem 1.1

| Step | Content | Place in the note | File | State |
|---|---|---|---|---|
| 1 | Pairs, points, regularity | Lemma 3.1 | `Basic.lean` | proved |
| 2 | Budgets | Lemma 3.1 | `Basic.lean` | proved |
| 3 | Double counts | Section 4.1 | `Counting.lean` | proved |
| 4 | s(s-q)(s-q-1) >= 0 and inequality (2) | Section 4.1 | `Counting.lean` | proved |
| 5 | Common set of a tight pair, value for a core | Section 4.2 | `Tight.lean` | proved |
| 6 | Tight pair without core | Lemma 4.1 | `Charging.lean` | proved |
| 7 | Four facts about cores | Lemma 4.2 | `Tight.lean` | proved |
| 8 | Charging, inequality (3) | Section 4.3 | `Charging.lean` | proved |
| 9 | Five local bounds | Section 4.4 | `Local.lean` | proved |
| 10 | Conclusion, q >= 4 | Section 4.5 | `Conclusion.lean` | proved |
| 11 | Conclusion, q = 3 | Section 4.5 | `Conclusion.lean` | proved |

Changes of the argument:

1. **Lemma 4.1.** Same statement, other proof: a remainder modulo q-1 instead of moving units in a list. See `PLAN.md`.
2. **Case q = 3, end.** The note takes the pair chosen by a core, with J = 2B. Here any positive pair with equality is used: the local bounds already show that it lies in a core set. The count 18 > 16 is the same.
3. **Inside, 2 <= f < q.** The note shows P(f) > 0 with a concave quadratic. Here f = a+2 and q = a+b+3 with a, b >= 0, and all coefficients of the difference are positive.
4. **Outside, f = 1, many common points.** The note counts at most q-1 entries >= q. Here each such entry is bounded by 2(q+1) f_xz, and the sum of f_xz is q-1. The bound is the same.

Observation: the bound for 2 <= f <= q "outside" does not use that the pair is outside. The note needs it only for J = 0.

## Stage 3: lower bound of Theorem 1.2

| Content | Place in the note | File | State |
|---|---|---|---|
| Regularity and budgets, second pair | Lemma 3.1 | `TwoBasic.lean` | proved |
| Bound for the form of the matrix Delta | Lemma 5.1 | `TwoMatrix.lean` | proved, only the part that is used |
| Signed count, inequalities (6), (7), (8) | Section 5.2, 5.3 | `TwoCount.lean` | proved |
| Tight pairs and cores | Lemma 5.2 | `TwoTight.lean` | proved |
| Tight pairs without core, inequality (9); end of q = 3 | Sections 5.3, 5.5 | `TwoOrdinary.lean` | proved |
| Shared charges and local bound | Section 5.4, Lemma 5.3 | `TwoLocal.lean` | proved |
| Conclusion | Section 5.5 | `TwoConclusion.lean` | proved |

Changes of the argument:

1. **Lemma 5.1.** The note uses the eigenvalues of Delta = N^-1 Phi N. Here there are no eigenvalues. N is square and its transpose is injective, so every vector on the blocks is c = N^T w. Then c·Delta c and |c|^2 are written in terms of w, and the bound |c·Delta c| <= (q+1)|c|^2 follows from three elementary inequalities for Phi. The statements about equal eigenvalues and equal traces are not proved, because they are not needed.
2. **Inequality (9).** Same statement. The note compares partial sums of sorted lists. Here: a bound for the sum of squares, and a remainder modulo q-1 in one case.
3. **Lemma 5.2 (c).** Same argument. The bound for the two sets U and V comes from the form at 1_U + 1_V and at 1_U - 1_V, instead of the norm of Delta.
4. **Lemma 5.2 (d).** Slightly stronger: at most one core as soon as f_p < q (the note says f_p <= 2).
5. **Conclusion.** The note gets f_p = 1 for every positive pair from the equality of the traces. Here it follows from the strict inequality in Lemma 5.3 for f_p >= 2. So the trace argument in Section 5.5 of the note is correct but not necessary.

## Stage 3: equality for prime powers

The construction is that of Section 2: the planes of PG(3,q), with a line or a point deleted. File `Projective.lean`.

- Points are the elements of the projective space of K^4 in Mathlib, planes are given by the linear forms up to a factor. K is the field with q elements.
- Proved: number of points and planes, q^2+q+1 points on a plane, three points lie in a plane, there is a set of q+1 points (a line) that meets every plane.
- **Difference.** The note says that the completed planes give q^3+q^2+q+1 blocks. As a set, the completed blocks could coincide in principle. Lean proves "at most q^3+q^2+q+1 blocks", and the lower bound then gives exactly this number. So for q >= 3 they never coincide.

## Form only, same argument

- Sums run over ordered pairs, so they are twice the sums of the note. `G` is 2H, `dd` is 2d, and `charge` and `jj` are twice the charges.
- Inequalities (2) and (6) are identities here: the loss is an exact sum over the pairs of different blocks.
- In Theorem 1.1 the last inequalities are multiplied by q, because R and K_f contain 2/q.
- A core is represented by its core set S; its blocks are the blocks that contain S.

## The fixed statements

The texts of `lower_bound` and `lower_bound_two` are unchanged since commits 2a8b346 and 3fb5ea9. After the import of the proof, Lean reads the powers `q ^ n` through another internal path (`Monoid` instead of the basic one). The two are equal by definition.
To leave no doubt, `ApprovedStatement.lean` and `ApprovedStatement2.lean` hold the statements without the import of the proof, and `Axioms.lean` proves them from the theorems.

## Not proved here

- The value of the Schönheim bound in Lemma 3.1. The proofs do not use it.
- Sections 6 to 8 of the note.

## Checks

- `build.ps1` builds everything with at most 8 threads and fails on `sorry`, `native_decide` or a new axiom.
- `checks/constants.py` checks the constants of Section 4 exactly for 3 <= q < 60. The proof does not use it.
- The Lean repositories of James Sealtiel were not opened.
