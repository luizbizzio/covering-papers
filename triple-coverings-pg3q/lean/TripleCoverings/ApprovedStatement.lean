/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

The statement of `lower_bound` as it was approved in stage 1 (commit 2a8b346), as a proposition.
This file has the same single import as the approved file, so Lean reads the powers `q ^ n` in the
same way as there. `Axioms.lean` checks that `lower_bound` proves this proposition.
-/
import Mathlib.Data.Fintype.Card

namespace TripleCoverings

universe u

/-- The approved statement of the lower bound of Theorem 1.1. -/
def ApprovedStatement : Prop :=
  ∀ (q : ℕ) (_hq : 3 ≤ q)
    (X : Type u) [Fintype X] (_hX : Fintype.card X = q ^ 3 + q ^ 2)
    (𝓑 : Finset (Finset X))
    (_hsize : ∀ B ∈ 𝓑, B.card = q ^ 2 + q)
    (_hcover : ∀ T : Finset X, T.card = 3 → ∃ B ∈ 𝓑, T ⊆ B),
    q ^ 3 + q ^ 2 + q + 1 ≤ 𝓑.card

end TripleCoverings