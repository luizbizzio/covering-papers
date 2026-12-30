/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

The statement of `lower_bound_two` as it was fixed at the start of stage 3, before the proof, as a
proposition, and a check that its hypotheses can hold. This file does not import the proof.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset

namespace TripleCoverings

universe u

/-- The statement of the lower bound of Theorem 1.2. -/
def ApprovedStatement2 : Prop :=
  ∀ (q : ℕ) (_hq : 3 ≤ q)
    (X : Type u) [Fintype X] (_hX : Fintype.card X = q ^ 3 + q ^ 2 + q)
    (𝓑 : Finset (Finset X))
    (_hsize : ∀ B ∈ 𝓑, B.card = q ^ 2 + q + 1)
    (_hcover : ∀ T : Finset X, T.card = 3 → ∃ B ∈ 𝓑, T ⊆ B),
    q ^ 3 + q ^ 2 + q + 1 ≤ 𝓑.card

/-- The hypotheses are not contradictory: for every `q ≥ 3` such a family exists, namely all
subsets with `q ^ 2 + q + 1` points. -/
theorem hypotheses_satisfiable_two (q : ℕ) (hq : 3 ≤ q) :
    ∃ 𝓑 : Finset (Finset (Fin (q ^ 3 + q ^ 2 + q))),
      (∀ B ∈ 𝓑, B.card = q ^ 2 + q + 1) ∧
      ∀ T : Finset (Fin (q ^ 3 + q ^ 2 + q)), T.card = 3 → ∃ B ∈ 𝓑, T ⊆ B := by
  refine ⟨Finset.univ.powersetCard (q ^ 2 + q + 1),
    fun B hB => (Finset.mem_powersetCard.1 hB).2, ?_⟩
  intro T hT
  have h₁ : T.card ≤ q ^ 2 + q + 1 := by omega
  have h₂ : q ^ 2 + q + 1 ≤ (Finset.univ : Finset (Fin (q ^ 3 + q ^ 2 + q))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have : 0 < q ^ 3 := Nat.pow_pos (by omega)
    omega
  obtain ⟨B, hTB, -, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) h₁ h₂
  exact ⟨B, Finset.mem_powersetCard.2 ⟨Finset.subset_univ B, hB⟩, hTB⟩

end TripleCoverings
