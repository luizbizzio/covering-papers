/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Lower bound of Theorem 1.2 of "Two families of triple covering numbers from PG(3,q)",
version 2.1, https://doi.org/10.5281/zenodo.25752958

The statement uses only notions of Mathlib. The proof is in the files `Two...lean` and ends in
`TwoConclusion.lean`; `Cfg2` is the assumption that a covering with fewer blocks exists.
-/
import Mathlib.Data.Fintype.Card
import TripleCoverings.TwoConclusion

namespace TripleCoverings

/-- **Theorem 1.2, lower bound.** Let `q ≥ 3` and let `X` be a finite set with
`q ^ 3 + q ^ 2 + q` points. If `𝓑` is a finite set of subsets of `X`, each with exactly
`q ^ 2 + q + 1` points, such that every subset of `X` with exactly 3 points is contained in a member
of `𝓑`, then `𝓑` has at least `q ^ 3 + q ^ 2 + q + 1` members. -/
theorem lower_bound_two (q : ℕ) (hq : 3 ≤ q)
    (X : Type*) [Fintype X] (hX : Fintype.card X = q ^ 3 + q ^ 2 + q)
    (𝓑 : Finset (Finset X))
    (hsize : ∀ B ∈ 𝓑, B.card = q ^ 2 + q + 1)
    (hcover : ∀ T : Finset X, T.card = 3 → ∃ B ∈ 𝓑, T ⊆ B) :
    q ^ 3 + q ^ 2 + q + 1 ≤ 𝓑.card := by
  classical
  by_contra hlt
  exact Cfg2.contradiction ⟨hq, hX, hsize, hcover, by omega⟩

end TripleCoverings
