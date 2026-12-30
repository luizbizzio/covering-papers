/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 4.1 of the note: intersections of two blocks, counted in two ways.
Sums over pairs run over ordered pairs `(x, y)`, `x ≠ y`, so they are twice the sums of the note.
-/
import TripleCoverings.Basic

namespace TripleCoverings

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The ordered pairs of different points. -/
def pairs (X : Type*) [DecidableEq X] [Fintype X] : Finset (X × X) := (univ : Finset X).offDiag

/-- Twice `H_p` of the note: `∑_z g_{pz} (g_{pz} + 1)`. -/
def G (𝓑 : Finset (Finset X)) (x y : X) : ℤ :=
  ∑ z ∈ others x y, g 𝓑 x y z * (g 𝓑 x y z + 1)

/-- The excess of an intersection size: `s (s - q) (s - q - 1)`. -/
def exc (q : ℕ) (B C : Finset X) : ℤ :=
  (#(B ∩ C) : ℤ) * (#(B ∩ C) - q) * (#(B ∩ C) - q - 1)

/-- `q` times twice the value `B + (q - 1) f (f - 1) + R f` (`U_f` of the note); the factor `q`
removes the fraction `2 / q` in `R`. -/
def bigU (q f : ℤ) : ℤ :=
  q * (q - 1) * (q ^ 2 + q - 2) + 2 * q * (q - 1) * (f * (f - 1))
    + (q - 1) * (q ^ 3 + 4 * q ^ 2 + 3 * q - 2) * f

lemma mem_pairs {p : X × X} : p ∈ pairs X ↔ p.1 ≠ p.2 := by simp [pairs]

omit [DecidableEq X] [Fintype X] in
lemma exc_int_nonneg (s q : ℤ) (hs : 0 ≤ s) : 0 ≤ s * (s - q) * (s - q - 1) := by
  rw [mul_assoc]
  refine mul_nonneg hs ?_
  rcases le_or_gt (s - q) 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
  · exact mul_nonneg h.le (by have : 1 ≤ s - q := h
                              linarith)

omit [Fintype X] in
/-- `s (s - q) (s - q - 1) ≥ 0`, a product of two consecutive integers. -/
lemma exc_nonneg (q : ℕ) (B C : Finset X) : 0 ≤ exc q B C :=
  exc_int_nonneg _ _ (by positivity)

omit [Fintype X] in
/-- Equality only for `s ∈ {0, q, q + 1}`. -/
lemma exc_eq_zero {q : ℕ} {B C : Finset X} (h : exc q B C = 0) :
    #(B ∩ C) = 0 ∨ #(B ∩ C) = q ∨ #(B ∩ C) = q + 1 := by
  unfold exc at h
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left; exact_mod_cast h
    · right; left; omega
  · right; right; omega

lemma sum_pairs_eq (F : X → X → ℤ) :
    ∑ p ∈ pairs X, F p.1 p.2 = ∑ x, ∑ y ∈ univ.erase x, F x y := by
  refine sum_finset_product _ _ _ fun p => ?_
  rw [mem_pairs]; simp [eq_comm]

/-- Points common to two blocks. -/
lemma sum_deg_sq (𝓑 : Finset (Finset X)) :
    ∑ x, (cnt 𝓑 x : ℤ) ^ 2 = ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) := by
  have e1 : ∀ x : X, (cnt 𝓑 x : ℤ) ^ 2
      = ∑ _r ∈ ({B ∈ 𝓑 | x ∈ B} : Finset (Finset X)) ×ˢ {B ∈ 𝓑 | x ∈ B}, (1 : ℤ) := by
    intro x; rw [sum_const, card_product, cnt]; simp [sq]
  have e2 : ∀ r : Finset X × Finset X, (#(r.1 ∩ r.2) : ℤ) = ∑ _x ∈ r.1 ∩ r.2, (1 : ℤ) := by
    intro r; simp
  simp_rw [e1, e2]
  refine sum_comm' fun x r => ?_
  simp only [mem_univ, mem_product, mem_filter, mem_inter]; tauto

/-- Pairs common to two blocks, with a weight on the pair of blocks. -/
lemma sum_pairs_Q (𝓑 : Finset (Finset X)) (w : Finset X × Finset X → ℤ) :
    ∑ p ∈ pairs X, ∑ r ∈ Q 𝓑 p.1 p.2 ×ˢ Q 𝓑 p.1 p.2, w r
      = ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1) * w r := by
  have e : ∀ r : Finset X × Finset X, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1) * w r
      = ∑ _p ∈ (r.1 ∩ r.2).offDiag, w r := by
    intro r
    rw [sum_const, nsmul_eq_mul, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  simp_rw [e]
  refine sum_comm' fun p r => ?_
  simp only [mem_pairs, mem_product, mem_Q, mem_offDiag, mem_inter]; tauto

/-- The points outside a pair, common to two blocks through the pair. -/
lemma sum_mu_sq (𝓑 : Finset (Finset X)) {x y : X} (hxy : x ≠ y) :
    ∑ z ∈ others x y, (cnt (Q 𝓑 x y) z : ℤ) ^ 2
      = ∑ r ∈ Q 𝓑 x y ×ˢ Q 𝓑 x y, ((#(r.1 ∩ r.2) : ℤ) - 2) := by
  have e1 : ∀ z : X, (cnt (Q 𝓑 x y) z : ℤ) ^ 2
      = ∑ _r ∈ ({B ∈ Q 𝓑 x y | z ∈ B} : Finset (Finset X)) ×ˢ {B ∈ Q 𝓑 x y | z ∈ B}, (1 : ℤ) := by
    intro z; rw [sum_const, card_product, cnt]; simp [sq]
  have e2 : ∀ r ∈ Q 𝓑 x y ×ˢ Q 𝓑 x y, ((#(r.1 ∩ r.2) : ℤ) - 2)
      = ∑ _z ∈ ((r.1 ∩ r.2).erase x).erase y, (1 : ℤ) := by
    intro r hr
    simp only [mem_product, mem_Q] at hr
    have hx : x ∈ r.1 ∩ r.2 := mem_inter.2 ⟨hr.1.2.1, hr.2.2.1⟩
    have hy : y ∈ (r.1 ∩ r.2).erase x := mem_erase.2 ⟨hxy.symm, mem_inter.2 ⟨hr.1.2.2, hr.2.2.2⟩⟩
    have h1 := card_erase_add_one hy
    have h2 := card_erase_add_one hx
    rw [sum_const, nsmul_eq_mul, mul_one]
    omega
  rw [sum_congr rfl e2]
  simp_rw [e1]
  refine sum_comm' fun z r => ?_
  simp only [mem_others, mem_product, mem_filter, mem_inter, mem_erase]; tauto

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

lemma sum_mu_sq_eq (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) :
    ∑ z ∈ others x y, (cnt (Q 𝓑 x y) z : ℤ) ^ 2
      = G 𝓑 x y + (f q 𝓑 x y + (q + 1)) * ((q : ℤ) ^ 2 + q - 2) := by
  have h1 := h.sum_mu hxy
  have h2 : (#(Q 𝓑 x y) : ℤ) = f q 𝓑 x y + (q + 1) := by unfold f; ring
  rw [← h2, ← h1, G, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold g; ring

lemma sum_one_pairs (h : Cfg q 𝓑) :
    ∑ _p ∈ pairs X, (1 : ℤ) = ((q : ℤ) ^ 3 + q ^ 2) * ((q : ℤ) ^ 3 + q ^ 2 - 1) := by
  rw [sum_pairs_eq fun _ _ => 1]
  simp_rw [sum_const, nsmul_eq_mul, mul_one, h.card_erase_univ]
  rw [sum_const, card_univ, h.hX, nsmul_eq_mul]; push_cast; ring

/-- `2 F = v q`. -/
lemma sum_f_pairs (h : Cfg q 𝓑) :
    ∑ p ∈ pairs X, f q 𝓑 p.1 p.2 = ((q : ℤ) ^ 3 + q ^ 2) * q := by
  rw [sum_pairs_eq (f q 𝓑)]
  simp_rw [h.sum_f]
  rw [sum_const, card_univ, h.hX, nsmul_eq_mul]; push_cast; ring

/-- Inequality (2) of the note, as an identity: the excesses of the intersections are the only
loss. -/
theorem sum_G (h : Cfg q 𝓑) :
    q * ∑ p ∈ pairs X, G 𝓑 p.1 p.2
      = q * ∑ r ∈ 𝓑.offDiag, exc q r.1 r.2 + ∑ p ∈ pairs X, bigU q (f q 𝓑 p.1 p.2) := by
  -- the three counts
  have s1 : ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ)
      = ((q : ℤ) ^ 3 + q ^ 2) * ((q : ℤ) ^ 2 + q + 1) ^ 2 := by
    rw [← sum_deg_sq]
    simp_rw [h.deg_eq]
    rw [sum_const, card_univ, h.hX, nsmul_eq_mul]; push_cast; ring
  have s2 : ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1)
      = ∑ p ∈ pairs X, (f q 𝓑 p.1 p.2 + (q + 1)) ^ 2 := by
    have := sum_pairs_Q 𝓑 fun _ => 1
    simp only [mul_one] at this
    rw [← this]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_const, card_product, nsmul_eq_mul]; unfold f; push_cast; ring
  have s3 : ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1) * (#(r.1 ∩ r.2) - 2)
      = ∑ p ∈ pairs X,
        (G 𝓑 p.1 p.2 + (f q 𝓑 p.1 p.2 + (q + 1)) * ((q : ℤ) ^ 2 + q - 2)) := by
    rw [← sum_pairs_Q 𝓑 fun r => (#(r.1 ∩ r.2) : ℤ) - 2]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_mu_sq 𝓑 (mem_pairs.1 hp), h.sum_mu_sq_eq (mem_pairs.1 hp)]
  -- the diagonal
  have s4 : ∑ r ∈ 𝓑 ×ˢ 𝓑, exc q r.1 r.2 = ∑ r ∈ 𝓑.offDiag, exc q r.1 r.2
      + ((q : ℤ) ^ 3 + q ^ 2 + q) * (((q : ℤ) ^ 2 + q) * q ^ 2 * (q ^ 2 - 1)) := by
    rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag, add_comm]
    congr 1
    rw [← h.card_eq, ← nsmul_eq_mul]
    refine sum_eq_card_nsmul fun B hB => ?_
    unfold exc
    rw [inter_self, h.size B hB]; push_cast; ring
  have s5 : ∑ r ∈ 𝓑 ×ˢ 𝓑, exc q r.1 r.2
      = ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1) * (#(r.1 ∩ r.2) - 2)
        - 2 * (q - 1) * ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1)
        + q * (q - 1) * ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) := by
    simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    unfold exc; ring
  have t1 := h.sum_one_pairs
  have t2 := h.sum_f_pairs
  -- expand the sums over pairs in terms of `∑ 1`, `∑ f`, `∑ f ^ 2`
  have e2 : ∑ p ∈ pairs X, (f q 𝓑 p.1 p.2 + ((q : ℤ) + 1)) ^ 2
      = ∑ p ∈ pairs X, f q 𝓑 p.1 p.2 ^ 2 + 2 * (q + 1) * ∑ p ∈ pairs X, f q 𝓑 p.1 p.2
        + ((q : ℤ) + 1) ^ 2 * ∑ _p ∈ pairs X, (1 : ℤ) := by
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  have e3 : ∑ p ∈ pairs X,
        (G 𝓑 p.1 p.2 + (f q 𝓑 p.1 p.2 + ((q : ℤ) + 1)) * ((q : ℤ) ^ 2 + q - 2))
      = ∑ p ∈ pairs X, G 𝓑 p.1 p.2 + ((q : ℤ) ^ 2 + q - 2) * ∑ p ∈ pairs X, f q 𝓑 p.1 p.2
        + ((q : ℤ) + 1) * ((q : ℤ) ^ 2 + q - 2) * ∑ _p ∈ pairs X, (1 : ℤ) := by
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  have e4 : ∑ p ∈ pairs X, bigU q (f q 𝓑 p.1 p.2)
      = 2 * q * (q - 1) * ∑ p ∈ pairs X, f q 𝓑 p.1 p.2 ^ 2
        + (((q : ℤ) - 1) * (q ^ 3 + 4 * q ^ 2 + 3 * q - 2) - 2 * q * (q - 1))
          * ∑ p ∈ pairs X, f q 𝓑 p.1 p.2
        + q * (q - 1) * ((q : ℤ) ^ 2 + q - 2) * ∑ _p ∈ pairs X, (1 : ℤ) := by
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by unfold bigU; ring
  rw [s1, s2, s3, e2, e3, t1, t2] at s5
  rw [e4, t1, t2]
  linear_combination (q : ℤ) * s4 - (q : ℤ) * s5

end Cfg

end TripleCoverings
