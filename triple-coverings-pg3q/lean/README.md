# Lean 4 proofs for "Two families of triple covering numbers from PG(3,q)"

This project holds formal proofs of Theorems 1.1 and 1.2 of the note *Two families of triple covering numbers from PG(3,q)* by Luiz Bizzio (all versions: <https://doi.org/10.5281/zenodo.25700343>).

## What is proved

A (v, k, 3) covering is a set of k-point subsets (blocks) of a set with v points, such that any three points lie in a block. C(v, k, 3) is the smallest number of blocks.

| Result | Lean name | File |
|---|---|---|
| Theorem 1.1, lower bound: C(q³+q², q²+q, 3) ≥ q³+q²+q+1 for every integer q ≥ 3 | `lower_bound` | `Statement.lean` |
| Theorem 1.2, lower bound: C(q³+q²+q, q²+q+1, 3) ≥ q³+q²+q+1 for every integer q ≥ 3 | `lower_bound_two` | `Statement2.lean` |
| Theorem 1.1, equality for prime powers q ≥ 3 | `isLeast_one`, `coveringNumber_one` | `Theorems.lean` |
| Theorem 1.2, equality for prime powers q ≥ 3 | `isLeast_two`, `coveringNumber_two` | `Theorems.lean` |
| C(36,12,3) = 40 and C(39,13,3) = 40 | `coveringNumber_36_12`, `coveringNumber_39_13` | `Theorems.lean` |
| C(80,20,3) = 85 and C(84,21,3) = 85 | `coveringNumber_80_20`, `coveringNumber_84_21` | `Theorems.lean` |
| The lower bounds when blocks may be repeated | `lower_bound_repeated`, `lower_bound_two_repeated` | `Variants.lean` |
| The lower bounds for blocks with at most k points | `lower_bound_at_most`, `lower_bound_two_at_most` | `Variants.lean` |

All files are in the folder `TripleCoverings`, and all names are in the namespace `TripleCoverings`.

**Not covered:** the value of the Schönheim bound in Lemma 3.1 of the note, and Sections 6 to 8 of the note (a nearby family, the computer checks, the open questions).

## Where to read the statements

Lean checks the proofs. A reader still has to check that the formal statements say what the note says. For this it is enough to read three short files:

1. `Statement.lean`: the lower bound of Theorem 1.1.
2. `Statement2.lean`: the lower bound of Theorem 1.2.
3. `CoveringNumber.lean`: the definition of a covering and of C(v, k, t). Then read the statements in `Theorems.lean`.

`StatementChecks.lean` and `ApprovedStatement2.lean` show that the hypotheses of the lower bounds can hold.
`ApprovedStatement.lean` and `ApprovedStatement2.lean` repeat the two lower bounds without importing the proofs, and `Axioms.lean` checks that the theorems prove them.

## How to build

You need [elan](https://github.com/leanprover/elan), the installer of Lean. Mathlib is downloaded during the build. The project then needs about 7 GB, and Lean itself about 4 GB.

Windows, with PowerShell:

```powershell
./build.ps1
```

Any system:

```
lake exe cache get
lake build
```

The versions are fixed: Lean 4.37.1 (file `lean-toolchain`) and Mathlib v4.37.1 (file `lake-manifest.json`, with the exact commits).

The build prints the axioms of the main results. For each one Lean must report only `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms. For the main results the build fails if this list changes. No proof uses `sorry` (an open step) or `native_decide`.

## How the proofs relate to the note

The Lean proofs follow Sections 2 to 5 of version 2.1 of the note, with some differences in the arguments. `PROGRESS.md` lists all of them and shows which file belongs to which part of the note. `PLAN.md` is the plan written before the proof.
Commit numbers in these files belong to the author's local repository, which is not public.

`checks/constants.py` is a small check of the constants of Section 4 with exact arithmetic. The proofs do not use it.

## Who wrote and checked this

The Lean code was written by an AI system, Claude Opus 5.6 (Anthropic), at the author's request. Another session of the same model checked the statements, the definitions and the axioms, and rebuilt the project in a separate copy. **No person has reviewed the proofs yet.**

The draft of James Sealtiel, *A proposed formula for triple covering numbers and projective-plane links in Schönheim-tight coverings*, states Theorem 1.2 of the note for q ≥ 4 as its Theorem 1.4, and its repository holds a Lean 4 proof of that theorem (<https://github.com/jamessmath/triple-covering-numbers>, commit `aeebcb0`). That is a separate work. The session that wrote the code here did not open the repositories of James Sealtiel while it worked on the proof; the remarks on this in `PLAN.md` and `PROGRESS.md` are about that session only. After the proof was finished, it opened one of them, <https://github.com/jamessmath/strength-four-point-deletion> (commit `5ab9492`), only to cite that work in the note. The session that checked the code had read the draft and a part of the Lean files in its repository (`Final.lean` and the axiom audit) before it checked our proof. It gave no proof ideas from them.

## Licence

MIT, see `LICENSE`. Mathlib is not part of this project; it has its own licence (Apache 2.0).
