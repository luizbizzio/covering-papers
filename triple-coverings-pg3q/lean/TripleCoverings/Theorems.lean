/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Theorems 1.1 and 1.2 of the note with equality for prime powers `q ≥ 3`, and the values for
`q = 3` and `q = 4`. The definitions are in `CoveringNumber.lean`.
-/
import TripleCoverings.Statement
import TripleCoverings.Statement2
import TripleCoverings.Projective

namespace TripleCoverings

/-- **Theorem 1.1, equality.** For a prime power `q ≥ 3` there is a
`(q ^ 3 + q ^ 2, q ^ 2 + q, 3)` covering with exactly `q ^ 3 + q ^ 2 + q + 1` blocks. -/
theorem exists_covering_one (q : ℕ) (hq : 3 ≤ q) (hpp : IsPrimePow q) :
    ∃ 𝓑 : Finset (Finset (Fin (q ^ 3 + q ^ 2))),
      IsCovering (q ^ 3 + q ^ 2) (q ^ 2 + q) 3 𝓑 ∧ 𝓑.card = q ^ 3 + q ^ 2 + q + 1 := by
  obtain ⟨𝓑, h, hle⟩ := construction_one hpp
  exact ⟨𝓑, h, le_antisymm hle (lower_bound q hq _ (Fintype.card_fin _) 𝓑 h.1 h.2)⟩

/-- **Theorem 1.2, equality.** For a prime power `q ≥ 3` there is a
`(q ^ 3 + q ^ 2 + q, q ^ 2 + q + 1, 3)` covering with exactly `q ^ 3 + q ^ 2 + q + 1` blocks. -/
theorem exists_covering_two (q : ℕ) (hq : 3 ≤ q) (hpp : IsPrimePow q) :
    ∃ 𝓑 : Finset (Finset (Fin (q ^ 3 + q ^ 2 + q))),
      IsCovering (q ^ 3 + q ^ 2 + q) (q ^ 2 + q + 1) 3 𝓑 ∧ 𝓑.card = q ^ 3 + q ^ 2 + q + 1 := by
  obtain ⟨𝓑, h, hle⟩ := construction_two hpp
  exact ⟨𝓑, h, le_antisymm hle (lower_bound_two q hq _ (Fintype.card_fin _) 𝓑 h.1 h.2)⟩

/-- **Theorem 1.1.** For a prime power `q ≥ 3`, the least number of blocks of a
`(q ^ 3 + q ^ 2, q ^ 2 + q, 3)` covering is `q ^ 3 + q ^ 2 + q + 1`. -/
theorem isLeast_one (q : ℕ) (hq : 3 ≤ q) (hpp : IsPrimePow q) :
    IsLeast (coveringSizes (q ^ 3 + q ^ 2) (q ^ 2 + q) 3) (q ^ 3 + q ^ 2 + q + 1) := by
  refine ⟨exists_covering_one q hq hpp, ?_⟩
  rintro n ⟨𝓑, h, rfl⟩
  exact lower_bound q hq _ (Fintype.card_fin _) 𝓑 h.1 h.2

/-- **Theorem 1.2.** For a prime power `q ≥ 3`, the least number of blocks of a
`(q ^ 3 + q ^ 2 + q, q ^ 2 + q + 1, 3)` covering is `q ^ 3 + q ^ 2 + q + 1`. -/
theorem isLeast_two (q : ℕ) (hq : 3 ≤ q) (hpp : IsPrimePow q) :
    IsLeast (coveringSizes (q ^ 3 + q ^ 2 + q) (q ^ 2 + q + 1) 3) (q ^ 3 + q ^ 2 + q + 1) := by
  refine ⟨exists_covering_two q hq hpp, ?_⟩
  rintro n ⟨𝓑, h, rfl⟩
  exact lower_bound_two q hq _ (Fintype.card_fin _) 𝓑 h.1 h.2

/-- `C(q ^ 3 + q ^ 2, q ^ 2 + q, 3) = q ^ 3 + q ^ 2 + q + 1` for prime powers `q ≥ 3`. -/
theorem coveringNumber_one (q : ℕ) (hq : 3 ≤ q) (hpp : IsPrimePow q) :
    coveringNumber (q ^ 3 + q ^ 2) (q ^ 2 + q) 3 = q ^ 3 + q ^ 2 + q + 1 :=
  coveringNumber_eq (isLeast_one q hq hpp)

/-- `C(q ^ 3 + q ^ 2 + q, q ^ 2 + q + 1, 3) = q ^ 3 + q ^ 2 + q + 1` for prime powers `q ≥ 3`. -/
theorem coveringNumber_two (q : ℕ) (hq : 3 ≤ q) (hpp : IsPrimePow q) :
    coveringNumber (q ^ 3 + q ^ 2 + q) (q ^ 2 + q + 1) 3 = q ^ 3 + q ^ 2 + q + 1 :=
  coveringNumber_eq (isLeast_two q hq hpp)

lemma isPrimePow_three : IsPrimePow 3 := Nat.prime_three.isPrimePow

lemma isPrimePow_four : IsPrimePow 4 :=
  (isPrimePow_nat_iff 4).2 ⟨2, 2, Nat.prime_two, by norm_num, by norm_num⟩

/-- `C(36, 12, 3) = 40`, with an optimal covering. -/
theorem isLeast_36_12 : IsLeast (coveringSizes 36 12 3) 40 := isLeast_one 3 le_rfl isPrimePow_three

/-- `C(39, 13, 3) = 40`, with an optimal covering. -/
theorem isLeast_39_13 : IsLeast (coveringSizes 39 13 3) 40 := isLeast_two 3 le_rfl isPrimePow_three

/-- `C(80, 20, 3) = 85`, with an optimal covering. -/
theorem isLeast_80_20 : IsLeast (coveringSizes 80 20 3) 85 :=
  isLeast_one 4 (by norm_num) isPrimePow_four

/-- `C(84, 21, 3) = 85`, with an optimal covering. -/
theorem isLeast_84_21 : IsLeast (coveringSizes 84 21 3) 85 :=
  isLeast_two 4 (by norm_num) isPrimePow_four

/-- `C(36, 12, 3) = 40`. -/
theorem coveringNumber_36_12 : coveringNumber 36 12 3 = 40 := coveringNumber_eq isLeast_36_12

/-- `C(39, 13, 3) = 40`. -/
theorem coveringNumber_39_13 : coveringNumber 39 13 3 = 40 := coveringNumber_eq isLeast_39_13

/-- `C(80, 20, 3) = 85`. -/
theorem coveringNumber_80_20 : coveringNumber 80 20 3 = 85 := coveringNumber_eq isLeast_80_20

/-- `C(84, 21, 3) = 85`. -/
theorem coveringNumber_84_21 : coveringNumber 84 21 3 = 85 := coveringNumber_eq isLeast_84_21

end TripleCoverings
