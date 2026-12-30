/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Checks for the reader of `Statement.lean`. They are not part of the proof.
-/
import TripleCoverings.Statement
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

namespace TripleCoverings

/-- The hypotheses are not contradictory: for every `q ≥ 3` such a family exists, namely all
subsets with `q ^ 2 + q` points. This check does not use `lower_bound`. -/
theorem hypotheses_satisfiable (q : ℕ) (hq : 3 ≤ q) :
    ∃ 𝓑 : Finset (Finset (Fin (q ^ 3 + q ^ 2))),
      (∀ B ∈ 𝓑, B.card = q ^ 2 + q) ∧
      ∀ T : Finset (Fin (q ^ 3 + q ^ 2)), T.card = 3 → ∃ B ∈ 𝓑, T ⊆ B := by
  refine ⟨Finset.univ.powersetCard (q ^ 2 + q), fun B hB => (Finset.mem_powersetCard.1 hB).2, ?_⟩
  intro T hT
  have h₁ : T.card ≤ q ^ 2 + q := by rw [hT]; nlinarith
  have h₂ : q ^ 2 + q ≤ (Finset.univ : Finset (Fin (q ^ 3 + q ^ 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (q ^ 2) hq]
  obtain ⟨B, hTB, -, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) h₁ h₂
  exact ⟨B, Finset.mem_powersetCard.2 ⟨Finset.subset_univ B, hB⟩, hTB⟩

/-- The case `q = 3` in numbers, `C(36, 12, 3) ≥ 40`. It follows from `lower_bound`. -/
example (𝓑 : Finset (Finset (Fin 36))) (hsize : ∀ B ∈ 𝓑, B.card = 12)
    (hcover : ∀ T : Finset (Fin 36), T.card = 3 → ∃ B ∈ 𝓑, T ⊆ B) : 40 ≤ 𝓑.card :=
  lower_bound 3 le_rfl (Fin 36) (by simp) 𝓑 hsize hcover

end TripleCoverings
