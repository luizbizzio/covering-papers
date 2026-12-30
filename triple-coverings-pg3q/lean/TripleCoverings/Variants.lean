/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Variants of the two lower bounds, as allowed in Section 3 of the note: blocks may be repeated (an
indexed family), and blocks may have fewer points.
-/
import TripleCoverings.Statement
import TripleCoverings.Statement2

namespace TripleCoverings

/-- From blocks with exactly `k` points, without repetition, to an indexed family of blocks with at
most `k` points: enlarge each block to `k` points, then forget the repetitions. -/
lemma family_of_finset {X : Type*} [Fintype X] {k N : ℕ} (hk : k ≤ Fintype.card X)
    (H : ∀ 𝓑 : Finset (Finset X), (∀ B ∈ 𝓑, B.card = k) →
      (∀ T : Finset X, T.card = 3 → ∃ B ∈ 𝓑, T ⊆ B) → N ≤ 𝓑.card)
    {ι : Type*} [Fintype ι] (B : ι → Finset X) (hsize : ∀ i, (B i).card ≤ k)
    (hcover : ∀ T : Finset X, T.card = 3 → ∃ i, T ⊆ B i) : N ≤ Fintype.card ι := by
  classical
  choose C hBC hC using fun i => Finset.exists_superset_card_eq (hsize i) hk
  refine (H (Finset.univ.image C) (fun D hD => ?_) fun T hT => ?_).trans Finset.card_image_le
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
    exact hC i
  · obtain ⟨i, hi⟩ := hcover T hT
    exact ⟨C i, Finset.mem_image_of_mem C (Finset.mem_univ i), hi.trans (hBC i)⟩

/-- Theorem 1.1, lower bound, for a family `B i` of blocks with at most `q ^ 2 + q` points;
repetitions are allowed. -/
theorem lower_bound_family (q : ℕ) (hq : 3 ≤ q)
    (X : Type*) [Fintype X] (hX : Fintype.card X = q ^ 3 + q ^ 2)
    (ι : Type*) [Fintype ι] (B : ι → Finset X)
    (hsize : ∀ i, (B i).card ≤ q ^ 2 + q)
    (hcover : ∀ T : Finset X, T.card = 3 → ∃ i, T ⊆ B i) :
    q ^ 3 + q ^ 2 + q + 1 ≤ Fintype.card ι := by
  refine family_of_finset ?_ (fun 𝓑 => lower_bound q hq X hX 𝓑) B hsize hcover
  have := Nat.le_self_pow (n := 3) (by norm_num) q
  omega

/-- Theorem 1.2, lower bound, for a family `B i` of blocks with at most `q ^ 2 + q + 1` points;
repetitions are allowed. -/
theorem lower_bound_two_family (q : ℕ) (hq : 3 ≤ q)
    (X : Type*) [Fintype X] (hX : Fintype.card X = q ^ 3 + q ^ 2 + q)
    (ι : Type*) [Fintype ι] (B : ι → Finset X)
    (hsize : ∀ i, (B i).card ≤ q ^ 2 + q + 1)
    (hcover : ∀ T : Finset X, T.card = 3 → ∃ i, T ⊆ B i) :
    q ^ 3 + q ^ 2 + q + 1 ≤ Fintype.card ι := by
  refine family_of_finset ?_ (fun 𝓑 => lower_bound_two q hq X hX 𝓑) B hsize hcover
  have := Nat.le_self_pow (n := 3) (by norm_num) q
  omega

/-- Theorem 1.1, lower bound, **repeated blocks**: the blocks are `B i`, and equal blocks with
different indices are counted separately. -/
theorem lower_bound_repeated (q : ℕ) (hq : 3 ≤ q)
    (X : Type*) [Fintype X] (hX : Fintype.card X = q ^ 3 + q ^ 2)
    (ι : Type*) [Fintype ι] (B : ι → Finset X)
    (hsize : ∀ i, (B i).card = q ^ 2 + q)
    (hcover : ∀ T : Finset X, T.card = 3 → ∃ i, T ⊆ B i) :
    q ^ 3 + q ^ 2 + q + 1 ≤ Fintype.card ι :=
  lower_bound_family q hq X hX ι B (fun i => (hsize i).le) hcover

/-- Theorem 1.2, lower bound, **repeated blocks**. -/
theorem lower_bound_two_repeated (q : ℕ) (hq : 3 ≤ q)
    (X : Type*) [Fintype X] (hX : Fintype.card X = q ^ 3 + q ^ 2 + q)
    (ι : Type*) [Fintype ι] (B : ι → Finset X)
    (hsize : ∀ i, (B i).card = q ^ 2 + q + 1)
    (hcover : ∀ T : Finset X, T.card = 3 → ∃ i, T ⊆ B i) :
    q ^ 3 + q ^ 2 + q + 1 ≤ Fintype.card ι :=
  lower_bound_two_family q hq X hX ι B (fun i => (hsize i).le) hcover

/-- Theorem 1.1, lower bound, **blocks with at most** `q ^ 2 + q` points. -/
theorem lower_bound_at_most (q : ℕ) (hq : 3 ≤ q)
    (X : Type*) [Fintype X] (hX : Fintype.card X = q ^ 3 + q ^ 2)
    (𝓑 : Finset (Finset X))
    (hsize : ∀ B ∈ 𝓑, B.card ≤ q ^ 2 + q)
    (hcover : ∀ T : Finset X, T.card = 3 → ∃ B ∈ 𝓑, T ⊆ B) :
    q ^ 3 + q ^ 2 + q + 1 ≤ 𝓑.card := by
  have h := lower_bound_family q hq X hX 𝓑 (fun B => B.1) (fun B => hsize B.1 B.2) fun T hT => by
    obtain ⟨B, hB, hTB⟩ := hcover T hT
    exact ⟨⟨B, hB⟩, hTB⟩
  rwa [Fintype.card_coe] at h

/-- Theorem 1.2, lower bound, **blocks with at most** `q ^ 2 + q + 1` points. -/
theorem lower_bound_two_at_most (q : ℕ) (hq : 3 ≤ q)
    (X : Type*) [Fintype X] (hX : Fintype.card X = q ^ 3 + q ^ 2 + q)
    (𝓑 : Finset (Finset X))
    (hsize : ∀ B ∈ 𝓑, B.card ≤ q ^ 2 + q + 1)
    (hcover : ∀ T : Finset X, T.card = 3 → ∃ B ∈ 𝓑, T ⊆ B) :
    q ^ 3 + q ^ 2 + q + 1 ≤ 𝓑.card := by
  have h := lower_bound_two_family q hq X hX 𝓑 (fun B => B.1) (fun B => hsize B.1 B.2)
    fun T hT => by
      obtain ⟨B, hB, hTB⟩ := hcover T hT
      exact ⟨⟨B, hB⟩, hTB⟩
  rwa [Fintype.card_coe] at h

end TripleCoverings
