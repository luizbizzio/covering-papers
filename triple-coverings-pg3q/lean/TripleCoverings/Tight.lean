/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 4.2 of the note: tight pairs and cores. A core is represented by its core set `S`; its
blocks are then the blocks that contain `S`.
-/
import TripleCoverings.Counting

namespace TripleCoverings

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The points common to all blocks through `x` and `y` (the set `S_p` of the note). -/
def common (𝓑 : Finset (Finset X)) (x y : X) : Finset X := {z | ∀ B ∈ Q 𝓑 x y, z ∈ B}

/-- `S` is the core set of a core: `S = S_p` for a tight pair `p`, and `S` has `q + 1` points. -/
def IsCore (q : ℕ) (𝓑 : Finset (Finset X)) (S : Finset X) : Prop :=
  ∃ x y, x ≠ y ∧ f q 𝓑 x y = 0 ∧ S = common 𝓑 x y ∧ #S = q + 1

/-- The blocks that contain `S`. For a core set `S` this is the core. -/
def through (𝓑 : Finset (Finset X)) (S : Finset X) : Finset (Finset X) := {B ∈ 𝓑 | S ⊆ B}

lemma mem_common {𝓑 : Finset (Finset X)} {x y z : X} :
    z ∈ common 𝓑 x y ↔ ∀ B ∈ Q 𝓑 x y, z ∈ B := by simp [common]

omit [Fintype X] in
lemma mem_through {𝓑 : Finset (Finset X)} {S B : Finset X} :
    B ∈ through 𝓑 S ↔ B ∈ 𝓑 ∧ S ⊆ B := by simp [through]

lemma left_mem_common (𝓑 : Finset (Finset X)) (x y : X) : x ∈ common 𝓑 x y :=
  mem_common.2 fun _ hB => (mem_Q.1 hB).2.1

lemma right_mem_common (𝓑 : Finset (Finset X)) (x y : X) : y ∈ common 𝓑 x y :=
  mem_common.2 fun _ hB => (mem_Q.1 hB).2.2

omit [Fintype X] in
/-- `g_{pz} ≤ λ_p - 1 = q + f_p`. -/
lemma g_le (q : ℕ) (𝓑 : Finset (Finset X)) (x y z : X) : g 𝓑 x y z ≤ q + f q 𝓑 x y := by
  have : cnt (Q 𝓑 x y) z ≤ #(Q 𝓑 x y) := card_filter_le _ _
  unfold g f; omega

omit [Fintype X] in
/-- `g_{pz} - q ≤ f_{xz}`. -/
lemma g_sub_le (q : ℕ) (𝓑 : Finset (Finset X)) (x y z : X) : g 𝓑 x y z - q ≤ f q 𝓑 x z := by
  have : cnt (Q 𝓑 x y) z ≤ #(Q 𝓑 x z) := by
    refine card_le_card fun B hB => ?_
    simp only [mem_filter, mem_Q] at hB ⊢
    tauto
  unfold g f; omega

/-- `z` lies in all blocks through `x, y` if and only if `g` has its largest value. -/
lemma mem_common_iff (q : ℕ) {𝓑 : Finset (Finset X)} {x y z : X} :
    z ∈ common 𝓑 x y ↔ g 𝓑 x y z = q + f q 𝓑 x y := by
  have : z ∈ common 𝓑 x y ↔ cnt (Q 𝓑 x y) z = #(Q 𝓑 x y) := by
    rw [mem_common, cnt, card_filter_eq_iff]
  rw [this]; unfold g f; omega

lemma common_eq (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) :
    common 𝓑 x y
      = insert x (insert y {z ∈ others x y | g 𝓑 x y z = q + f q 𝓑 x y}) := by
  ext z
  simp only [mem_insert, mem_filter, mem_others, ← mem_common_iff]
  by_cases hx : z = x
  · subst hx; simp [left_mem_common]
  by_cases hy : z = y
  · subst hy; simp [right_mem_common]
  simp [hx, hy]

lemma card_common (q : ℕ) (𝓑 : Finset (Finset X)) {x y : X} (hxy : x ≠ y) :
    #(common 𝓑 x y) = #{z ∈ others x y | g 𝓑 x y z = q + f q 𝓑 x y} + 2 := by
  rw [common_eq q, card_insert_of_notMem, card_insert_of_notMem]
  · simp [mem_others]
  · simp [mem_others, hxy]

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

/-- For a tight pair, the entries equal to `q` and the rest of the sum. -/
lemma tight_split (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0) :
    (#{z ∈ others x y | g 𝓑 x y z = q} : ℤ) * q
      + ∑ z ∈ others x y with ¬ g 𝓑 x y z = q, g 𝓑 x y z = q * (q - 1) := by
  have h1 := h.sum_g hxy
  rw [ht, mul_zero, add_zero, ← sum_filter_add_sum_filter_not _ fun z => g 𝓑 x y z = q] at h1
  rw [← h1, add_left_inj, ← nsmul_eq_mul]
  exact (sum_eq_card_nsmul fun z hz => (mem_filter.1 hz).2).symm

/-- The common set of a tight pair has at most `q + 1` points. -/
lemma card_common_le (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0) :
    #(common 𝓑 x y) ≤ q + 1 := by
  have h1 := h.tight_split hxy ht
  have h2 : 0 ≤ ∑ z ∈ others x y with ¬ g 𝓑 x y z = q, g 𝓑 x y z :=
    sum_nonneg fun z hz => h.g_nonneg hxy (mem_filter.1 hz).1
  have hq := h.hqz
  rw [card_common q 𝓑 hxy, ht, add_zero]
  have h3 : (#{z ∈ others x y | g 𝓑 x y z = q} : ℤ) ≤ q - 1 := by
    refine le_of_mul_le_mul_right ?_ (show (0 : ℤ) < q by linarith)
    linarith
  omega

/-- For a core pair, every point outside the common set has `g = 0`. -/
lemma g_eq_zero_of_core (h : Cfg q 𝓑) {x y z : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0)
    (hc : #(common 𝓑 x y) = q + 1) (hz : z ∉ common 𝓑 x y) : g 𝓑 x y z = 0 := by
  have h1 := h.tight_split hxy ht
  rw [card_common q 𝓑 hxy, ht, add_zero] at hc
  have h3 : (#{z ∈ others x y | g 𝓑 x y z = q} : ℤ) = q - 1 := by omega
  rw [h3] at h1
  have h4 : ∑ z ∈ others x y with ¬ g 𝓑 x y z = q, g 𝓑 x y z = 0 := by linarith
  have hzo : z ∈ others x y := by
    rw [mem_others]
    exact ⟨fun e => hz (e ▸ right_mem_common 𝓑 x y), fun e => hz (e ▸ left_mem_common 𝓑 x y)⟩
  refine (sum_eq_zero_iff_of_nonneg fun z hz => h.g_nonneg hxy (mem_filter.1 hz).1).1 h4 z ?_
  rw [mem_common_iff q, ht, add_zero] at hz
  exact mem_filter.2 ⟨hzo, hz⟩

/-- `H_p = A` for a core pair: here `G = 2 A = (q - 1) q (q + 1)`. -/
lemma G_core (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0)
    (hc : #(common 𝓑 x y) = q + 1) : G 𝓑 x y = ((q : ℤ) - 1) * (q * (q + 1)) := by
  unfold G
  rw [← sum_filter_add_sum_filter_not _ fun z => g 𝓑 x y z = q]
  have h1 : ∑ z ∈ others x y with ¬ g 𝓑 x y z = q, g 𝓑 x y z * (g 𝓑 x y z + 1) = 0 := by
    refine sum_eq_zero fun z hz => ?_
    rw [h.g_eq_zero_of_core hxy ht hc, zero_mul]
    rw [mem_common_iff q, ht, add_zero]; exact (mem_filter.1 hz).2
  have h2 : ∑ z ∈ others x y with g 𝓑 x y z = q, g 𝓑 x y z * (g 𝓑 x y z + 1)
      = #{z ∈ others x y | g 𝓑 x y z = q} • ((q : ℤ) * (q + 1)) :=
    sum_eq_card_nsmul fun z hz => by rw [(mem_filter.1 hz).2]
  rw [card_common q 𝓑 hxy, ht, add_zero] at hc
  have h3 : (#{z ∈ others x y | g 𝓑 x y z = q} : ℤ) = q - 1 := by omega
  rw [h1, h2, nsmul_eq_mul, h3, add_zero]

/-! ### Lemma 4.2 of the note -/

/-- The blocks of the defining pair are the blocks that contain the core set. -/
lemma Q_eq_through_common (𝓑 : Finset (Finset X)) (x y : X) :
    Q 𝓑 x y = through 𝓑 (common 𝓑 x y) := by
  ext B
  rw [mem_through]
  refine ⟨fun hB => ⟨(mem_Q.1 hB).1, fun z hz => mem_common.1 hz B hB⟩, fun hB => mem_Q.2
    ⟨hB.1, hB.2 (left_mem_common 𝓑 x y), hB.2 (right_mem_common 𝓑 x y)⟩⟩

omit [Fintype X] in
lemma card_Q_of_tight {x y : X} (ht : f q 𝓑 x y = 0) : #(Q 𝓑 x y) = q + 1 := by
  unfold f at ht; omega

lemma core_card_through {S : Finset X} (hS : IsCore q 𝓑 S) : #(through 𝓑 S) = q + 1 := by
  obtain ⟨x, y, -, ht, rfl, -⟩ := hS
  rw [← Q_eq_through_common, card_Q_of_tight ht]

omit [Fintype X] in
lemma through_subset_Q {S : Finset X} {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    through 𝓑 S ⊆ Q 𝓑 x y := fun _ hB =>
  mem_Q.2 ⟨(mem_through.1 hB).1, (mem_through.1 hB).2 hx, (mem_through.1 hB).2 hy⟩

/-- Lemma 4.2 (a): a tight pair inside a core set has the same blocks. -/
lemma core_Q_eq {S : Finset X} (hS : IsCore q 𝓑 S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (ht : f q 𝓑 x y = 0) : Q 𝓑 x y = through 𝓑 S :=
  (eq_of_subset_of_card_le (through_subset_Q hx hy)
    (by rw [core_card_through hS, card_Q_of_tight ht])).symm

/-- A tight pair lies in at most one core set, its own common set. -/
lemma core_eq_common {S : Finset X} (hS : IsCore q 𝓑 S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (ht : f q 𝓑 x y = 0) : S = common 𝓑 x y := by
  have h1 := core_Q_eq hS hx hy ht
  obtain ⟨a, b, -, -, rfl, -⟩ := hS
  ext z
  rw [mem_common, mem_common, h1, ← Q_eq_through_common]

/-- Every point outside a core set lies in exactly one block of the core. -/
lemma core_out (h : Cfg q 𝓑) {S : Finset X} (hS : IsCore q 𝓑 S) {z : X} (hz : z ∉ S) :
    cnt (through 𝓑 S) z = 1 := by
  obtain ⟨x, y, hxy, ht, rfl, hc⟩ := hS
  have := h.g_eq_zero_of_core hxy ht hc hz
  rw [← Q_eq_through_common]
  unfold g at this; omega

/-- Lemma 4.2 (b): a core set contains a positive pair. -/
lemma core_pos (h : Cfg q 𝓑) {S : Finset X} (hS : IsCore q 𝓑 S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ 0 < f q 𝓑 a b := by
  by_contra! hcon
  have hcS : #S = q + 1 := by obtain ⟨_, _, _, _, _, hc⟩ := hS; exact hc
  have hT := core_card_through hS
  -- a block outside the core meets `S` in at most one point
  have h1 : ∀ B ∈ 𝓑 \ through 𝓑 S, #(S ∩ B) ≤ 1 := by
    intro B hB
    rw [mem_sdiff] at hB
    rw [card_le_one]
    intro a ha b hb
    rw [mem_inter] at ha hb
    by_contra hab
    have ht := le_antisymm (hcon a ha.1 b hb.1 hab) (h.f_nonneg hab)
    exact hB.2 (core_Q_eq hS ha.1 hb.1 ht ▸ mem_Q.2 ⟨hB.1, ha.2, hb.2⟩)
  have h2 : ∀ B ∈ through 𝓑 S, #(S ∩ B) = q + 1 := fun B hB => by
    rw [inter_eq_left.2 (mem_through.1 hB).2, hcS]
  have h3 := sum_cnt 𝓑 S
  have hsub : through 𝓑 S ⊆ 𝓑 := filter_subset _ _
  rw [← sum_sdiff hsub, sum_congr rfl h2, sum_const, hT, smul_eq_mul] at h3
  have h4 : ∑ B ∈ 𝓑 \ through 𝓑 S, #(S ∩ B) ≤ #(𝓑 \ through 𝓑 S) := by
    simpa using sum_le_card_nsmul _ _ 1 h1
  have h5 := card_sdiff_add_card_eq_card hsub
  have h6 : (∑ z ∈ S, (cnt 𝓑 z : ℤ)) = (q + 1) * ((q : ℤ) ^ 2 + q + 1) := by
    simp_rw [h.deg_eq]; rw [sum_const, hcS, nsmul_eq_mul]; push_cast; ring
  have h7 := h.card_eq
  have h8 : (∑ z ∈ S, (cnt 𝓑 z : ℤ))
      ≤ (#(𝓑 \ through 𝓑 S) : ℤ) + (q + 1) * (q + 1) := by
    rw [← Nat.cast_sum, h3]; push_cast; exact_mod_cast Nat.add_le_add_right h4 _
  have h9 : (#(𝓑 \ through 𝓑 S) : ℤ) + (q + 1) = #𝓑 := by rw [← h5, hT]; push_cast; ring
  nlinarith

/-- Lemma 4.2 (c): two different cores share at most one block. -/
lemma core_inter (h : Cfg q 𝓑) {S S' : Finset X} (hS : IsCore q 𝓑 S) (hS' : IsCore q 𝓑 S')
    (hne : S ≠ S') : #(through 𝓑 S ∩ through 𝓑 S') ≤ 1 := by
  have hc : #S = q + 1 := by obtain ⟨_, _, _, _, _, hc⟩ := hS; exact hc
  have hc' : #S' = q + 1 := by obtain ⟨_, _, _, _, _, hc⟩ := hS'; exact hc
  obtain ⟨z, hz', hz⟩ : ∃ z ∈ S', z ∉ S := by
    by_contra! hcon
    exact hne (eq_of_subset_of_card_le hcon (by rw [hc, hc'])).symm
  rw [← h.core_out hS hz]
  refine card_le_card fun B hB => ?_
  rw [mem_inter] at hB
  exact mem_filter.2 ⟨hB.1, (mem_through.1 hB.2).2 hz'⟩

/-- Lemma 4.2 (d), first part: if `f_p < q`, at most one core set contains `p`. -/
lemma core_unique (h : Cfg q 𝓑) {S S' : Finset X} (hS : IsCore q 𝓑 S) (hS' : IsCore q 𝓑 S')
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hx' : x ∈ S') (hy' : y ∈ S')
    (hf : f q 𝓑 x y < q) : S = S' := by
  by_contra hne
  have h1 := h.core_inter hS hS' hne
  have h2 := card_union_add_card_inter (through 𝓑 S) (through 𝓑 S')
  have h3 := card_le_card (union_subset (through_subset_Q (𝓑 := 𝓑) hx hy)
    (through_subset_Q (𝓑 := 𝓑) hx' hy'))
  rw [core_card_through hS, core_card_through hS'] at h2
  unfold f at hf
  omega

/-- Lemma 4.2 (d), second part: at most two core sets contain a given pair. -/
lemma core_not_three (h : Cfg q 𝓑) {S₁ S₂ S₃ : Finset X} (h₁ : IsCore q 𝓑 S₁)
    (h₂ : IsCore q 𝓑 S₂) (h₃ : IsCore q 𝓑 S₃) (h12 : S₁ ≠ S₂) (h13 : S₁ ≠ S₃) (h23 : S₂ ≠ S₃)
    {x y : X} (hxy : x ≠ y) (x₁ : x ∈ S₁) (y₁ : y ∈ S₁) (x₂ : x ∈ S₂) (y₂ : y ∈ S₂)
    (x₃ : x ∈ S₃) (y₃ : y ∈ S₃) : False := by
  have i12 := h.core_inter h₁ h₂ h12
  have i13 := h.core_inter h₁ h₃ h13
  have i23 := h.core_inter h₂ h₃ h23
  have u12 := card_union_add_card_inter (through 𝓑 S₁) (through 𝓑 S₂)
  have hsub := union_subset (through_subset_Q (𝓑 := 𝓑) x₁ y₁) (through_subset_Q (𝓑 := 𝓑) x₂ y₂)
  have hf := h.f_le hxy
  have hq := h.hq
  rw [core_card_through h₁, core_card_through h₂] at u12
  -- the blocks of the first two cores are all blocks through `x, y`
  have heq : through 𝓑 S₁ ∪ through 𝓑 S₂ = Q 𝓑 x y := by
    refine eq_of_subset_of_card_le hsub ?_
    unfold f at hf; omega
  have h3 : through 𝓑 S₃ ⊆ (through 𝓑 S₁ ∩ through 𝓑 S₃) ∪ (through 𝓑 S₂ ∩ through 𝓑 S₃) := by
    rw [← union_inter_distrib_right, heq]
    exact subset_inter (through_subset_Q x₃ y₃) subset_rfl
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  rw [core_card_through h₃] at h4
  omega

end Cfg

end TripleCoverings
