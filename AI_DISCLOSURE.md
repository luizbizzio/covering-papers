# Use of AI

This file repeats what the published note says about the use of AI, word for word, with the LaTeX references written out. Source: L. Bizzio, *Two families of triple covering numbers from PG(3,q)*, version 2.2, 30 December 2026, doi:[10.5281/zenodo.25772396](https://doi.org/10.5281/zenodo.25772396), file [triple-coverings-pg3q/paper.pdf](triple-coverings-pg3q/paper.pdf). If this file and the note differ, the note holds.

## From the abstract

> Both proofs were found and written by an AI system. Both theorems, with the equality for prime powers q ≥ 3, also have a formal proof in Lean 4 (Section 9), written by another AI system. No person has reviewed the proofs yet (Section 10).

## From Section 6, A nearby family

> The square-matrix argument also works when the budgets (1) differ. This was pointed out by an AI system, a separate session of Astra 6.3 (Section 10).

## From Section 9, A formal proof in Lean 4

> **Relation to other work.** The Lean proof of Theorem 1.4 of the draft [13] of James Sealtiel, for q ≥ 4, is a separate work, and so are the Lean proofs of [14] and [15]; we ran none of them. The session that wrote our Lean proof did not open the repositories of [13] and [14]. It opened the repository of [15] only to cite that work, after our Lean proof was finished. The session that checked it had read the draft [13] and a part of the Lean files in its repository (`Final.lean` and the axiom audit) before it checked our proof; it gave no proof ideas from them.

> **Who wrote and checked it.** The Lean code was written by Claude Opus 5.6. Another session of the same model checked the statements, the definition of the covering number and the axioms, and rebuilt the project in a separate copy. No person has reviewed the statements, the code or the written proofs yet.

## Section 10, Use of AI

> The author set the goal of determining exact covering numbers and directed the work. The proofs of both lower bounds were found and written by an AI system, Astra 6.3, used through Codex. The idea of using the square incidence matrix in the proof of Theorem 1.2 came from the author's reviewer, Claude Opus 5.6. A separate session of Astra 6.3 refereed version 2 without seeing the earlier checks; the proof of Lemma 5.2(c) and the remark of Section 6 come from the report of that session. The text of this note and its program were written by Claude (Anthropic) from Astra's proofs and the report of that session. The proof of Theorem 1.1 was checked line by line, and with the program, by two Claude models (Opus 5.5 and Opus 5.6), and a separate session of Astra 6.3 refereed version 1 without seeing the earlier checks. Before the review of version 2, the proof of Theorem 1.2 was read step by step by Claude Opus 5.6 and checked line by line, and with the program, by Claude Opus 5.5. After the changes made in response to the AI review, the changed text was read line by line by both Claude models (Opus 5.5 and Opus 5.6), and Claude Opus 5.5 ran the program of Section 7 again. The changes of version 2.1, the program `count_c120_blocks.py` and the check of the logs described in Section 1 were made by Claude Opus 5.5 at the author's request; the theorems and proofs were not changed. The Lean proof of Section 9 was written by Claude Opus 5.6, from the text of version 2.1; another session of the same model checked its statements and axioms and rebuilt it. The changes of version 2.2 were also written by Claude Opus 5.6. **No person has reviewed the proofs yet**, neither the written ones nor the Lean proof. Errors are the responsibility of the author.

## References [13] to [15] of the note

- [13] James Sealtiel, A proposed formula for triple covering numbers and projective-plane links in Schönheim-tight coverings, research draft dated 21 December 2026, GitHub repository <https://github.com/jamessmath/triple-covering-numbers>, commit `e90bbe2`; Lean 4 proof of its Theorem 1.4 added in commit `aeebcb0`, 29 December 2026.
- [14] James Sealtiel, The exact covering number C(120,40,4) = 121, preprint, version 1.0.0, dated 28 December 2026, GitHub repository <https://github.com/jamessmath/exact-covering-C120-40-4>, commit `cbbdffd`.
- [15] James Sealtiel, Point deletion and an exact family of strength-four covering numbers, research draft dated 29 December 2026, with a Lean 4 proof, GitHub repository <https://github.com/jamessmath/strength-four-point-deletion>, commit `5ab9492714d0b482efedcb592704137c10050ef7`.
