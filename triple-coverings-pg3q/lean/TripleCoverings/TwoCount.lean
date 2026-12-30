/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 5.2 of the note: the signed count. All sums run over ordered pairs, of points and of
blocks. So `dd` is `2 d_p` of the note.
-/
import TripleCoverings.TwoMatrix

namespace TripleCoverings

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

omit [Fintype X] in
/-- The sum of the entries of `Δ` over the ordered pairs of blocks of `T`. -/
def DD (q : ℕ) (T : Finset (Finset X)) : ℤ := ∑ r ∈ T ×ˢ T, D q r.1 r.2

omit [Fintype X] in
/-- Twice `d_p` of the note. -/
def dd (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : ℤ := DD q (Q 𝓑 x y)

omit [Fintype X] in
/-- `(s - l) (s (s - 1) - l (l + 1))` with `l = q + 1`, for two different blocks. -/
def exc2 (q : ℕ) (B C : Finset X) : ℤ :=
  ((#(B ∩ C) : ℤ) - (q + 1)) * (#(B ∩ C) - (q + 2)) * (#(B ∩ C) + (q + 1))

omit [Fintype X] in
lemma exc2_nonneg (q : ℕ) (B C : Finset X) : 0 ≤ exc2 q B C := by
  unfold exc2
  refine mul_nonneg ?_ (by positivity)
  rcases le_or_gt (#(B ∩ C) : ℤ) (q + 1) with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) (by have : (q : ℤ) + 1 + 1 ≤ #(B ∩ C) := h
                                       linarith)

omit [Fintype X] in
/-- Equality only for `s ∈ {q + 1, q + 2}`. -/
lemma exc2_eq_zero {q : ℕ} {B C : Finset X} (h : exc2 q B C = 0) :
    #(B ∩ C) = q + 1 ∨ #(B ∩ C) = q + 2 := by
  unfold exc2 at h
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left; omega
    · right; omega
  · omega

/-- Points common to a block of `U` and a block of `V`. -/
lemma sum_cnt_mul (U V : Finset (Finset X)) :
    ∑ x, (cnt U x : ℤ) * cnt V x = ∑ r ∈ U ×ˢ V, (#(r.1 ∩ r.2) : ℤ) := by
  have e1 : ∀ x : X, (cnt U x : ℤ) * cnt V x
      = ∑ _r ∈ ({B ∈ U | x ∈ B} : Finset (Finset X)) ×ˢ {B ∈ V | x ∈ B}, (1 : ℤ) := by
    intro x; rw [sum_const, card_product, cnt, cnt]; simp
  have e2 : ∀ r : Finset X × Finset X, (#(r.1 ∩ r.2) : ℤ) = ∑ _x ∈ r.1 ∩ r.2, (1 : ℤ) := by
    intro r; simp
  simp_rw [e1, e2]
  refine sum_comm' fun x r => ?_
  simp only [mem_univ, mem_product, mem_filter, mem_inter]; tauto

namespace Cfg2

variable {q : ℕ} {𝓑 : Finset (Finset X)}

lemma DD_eq (h : Cfg2 q 𝓑) {T : Finset (Finset X)} (hT : T ⊆ 𝓑) :
    DD q T = ∑ z, (cnt T z : ℤ) ^ 2 - (q + 1) * (#T : ℤ) ^ 2 - q ^ 2 * #T := by
  have e1 : ∀ r ∈ T ×ˢ T, D q r.1 r.2
      = (#(r.1 ∩ r.2) : ℤ) - (q + 1) - if r.1 = r.2 then (q : ℤ) ^ 2 else 0 := by
    intro r hr
    unfold D
    split_ifs with hrr
    · have := h.sizez (hT (mem_product.1 hr).2)
      rw [hrr, inter_self, this]; ring
    · ring
  have e2 : ∑ r ∈ T ×ˢ T, (if r.1 = r.2 then (q : ℤ) ^ 2 else 0) = q ^ 2 * #T := by
    rw [sum_product]
    simp_rw [sum_ite_eq]
    rw [sum_ite_mem, inter_self, sum_const, nsmul_eq_mul]; ring
  rw [DD, sum_congr rfl e1, sum_sub_distrib, sum_sub_distrib, e2, sum_deg_sq, sum_const,
    card_product, nsmul_eq_mul]
  push_cast; ring

/-- Lemma 5.1 for a vector with value `a` on `U` and `b` on `V`. -/
lemma form_bound (h : Cfg2 q 𝓑) {U V : Finset (Finset X)} (hU : U ⊆ 𝓑) (hV : V ⊆ 𝓑)
    (hd : Disjoint U V) (a b : ℚ) :
    a ^ 2 * DD q U + b ^ 2 * DD q V + 2 * a * b * (∑ r ∈ U ×ˢ V, D q r.1 r.2 : ℤ)
        ≤ (q + 1) * (a ^ 2 * #U + b ^ 2 * #V) ∧
    -((q + 1) * (a ^ 2 * #U + b ^ 2 * #V))
        ≤ a ^ 2 * DD q U + b ^ 2 * DD q V + 2 * a * b * (∑ r ∈ U ×ˢ V, D q r.1 r.2 : ℤ) := by
  set c : Finset X → ℚ := fun B => (if B ∈ U then a else 0) + if B ∈ V then b else 0 with hc
  have hsub : ∀ {S : Finset (Finset X)}, S ⊆ 𝓑 → ∀ (F : Finset X → ℚ),
      ∑ B ∈ 𝓑, (if B ∈ S then F B else 0) = ∑ B ∈ S, F B := fun hS F => by
    rw [sum_ite_mem, inter_eq_right.2 hS]
  have e1 : ∑ B ∈ 𝓑, c B ^ 2 = a ^ 2 * #U + b ^ 2 * #V := by
    have : ∀ B, c B ^ 2 = (if B ∈ U then a ^ 2 else 0) + if B ∈ V then b ^ 2 else 0 := by
      intro B
      by_cases h1 : B ∈ U
      · have h2 : B ∉ V := disjoint_left.1 hd h1
        simp [hc, h1, h2]
      · by_cases h2 : B ∈ V <;> simp [hc, h1, h2]
    simp_rw [this]
    rw [sum_add_distrib, hsub hU fun _ => a ^ 2, hsub hV fun _ => b ^ 2]
    simp only [sum_const, nsmul_eq_mul]; ring
  -- a double sum over `S × S'`
  have e2 : ∀ {S S' : Finset (Finset X)}, S ⊆ 𝓑 → S' ⊆ 𝓑 →
      ∑ B ∈ 𝓑, ∑ C ∈ 𝓑, (if B ∈ S then if C ∈ S' then (D q B C : ℚ) else 0 else 0)
        = ((∑ r ∈ S ×ˢ S', D q r.1 r.2 : ℤ) : ℚ) := by
    intro S S' hS hS'
    rw [sum_product, Int.cast_sum]
    have : ∀ B, ∑ C ∈ 𝓑, (if B ∈ S then if C ∈ S' then (D q B C : ℚ) else 0 else 0)
        = if B ∈ S then ∑ C ∈ S', (D q B C : ℚ) else 0 := by
      intro B
      split_ifs
      · exact hsub hS' _
      · exact sum_const_zero
    simp_rw [this]
    rw [hsub hS]
    exact sum_congr rfl fun B _ => by push_cast; rfl
  have e3 : ∑ r ∈ V ×ˢ U, D q r.1 r.2 = ∑ r ∈ U ×ˢ V, D q r.1 r.2 := by
    rw [sum_product, sum_product, sum_comm]
    exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => D_comm _ _ _
  have e4 : ∑ B ∈ 𝓑, ∑ C ∈ 𝓑, (D q B C : ℚ) * (c B * c C)
      = a ^ 2 * DD q U + b ^ 2 * DD q V + 2 * a * b * (∑ r ∈ U ×ˢ V, D q r.1 r.2 : ℤ) := by
    have e5 : ∀ B C, (D q B C : ℚ) * (c B * c C)
        = a ^ 2 * (if B ∈ U then if C ∈ U then (D q B C : ℚ) else 0 else 0)
          + b ^ 2 * (if B ∈ V then if C ∈ V then (D q B C : ℚ) else 0 else 0)
          + a * b * (if B ∈ U then if C ∈ V then (D q B C : ℚ) else 0 else 0)
          + a * b * (if B ∈ V then if C ∈ U then (D q B C : ℚ) else 0 else 0) := by
      intro B C
      simp only [hc]
      split_ifs <;> ring
    simp_rw [e5, sum_add_distrib, ← mul_sum]
    rw [e2 hU hU, e2 hV hV, e2 hU hV, e2 hV hU, e3, DD, DD]
    ring
  rw [← e4, ← e1]
  exact ⟨h.quad_le c, h.quad_ge c⟩

/-- Inequality `u · Δ u ≤ (q + 1) |u| ^ 2` for the indicator vector of `T`. -/
lemma DD_le (h : Cfg2 q 𝓑) {T : Finset (Finset X)} (hT : T ⊆ 𝓑) : DD q T ≤ (q + 1) * #T := by
  have h1 := (h.form_bound hT (empty_subset _) (disjoint_empty_right _) 1 0).1
  simp only [card_empty] at h1
  have h2 : (DD q T : ℚ) ≤ (q + 1) * #T := by
    push_cast at h1 ⊢; linarith
  exact_mod_cast h2

/-- `1_U · Δ 1_V ≤ (q + 1) (|U| + |V|) / 2` for disjoint `U`, `V`. -/
lemma cross_le (h : Cfg2 q 𝓑) {U V : Finset (Finset X)} (hU : U ⊆ 𝓑) (hV : V ⊆ 𝓑)
    (hd : Disjoint U V) : 2 * ∑ r ∈ U ×ˢ V, D q r.1 r.2 ≤ (q + 1) * (#U + #V) := by
  have h1 := (h.form_bound hU hV hd 1 1).1
  have h2 := (h.form_bound hU hV hd 1 (-1)).2
  have h3 : (2 : ℚ) * (∑ r ∈ U ×ˢ V, D q r.1 r.2 : ℤ) ≤ (q + 1) * (#U + #V) := by linarith
  exact_mod_cast h3

/-- `∑_{i < j} δ_{ij} = F`. -/
lemma DD_all (h : Cfg2 q 𝓑) : DD q 𝓑 = ((q : ℤ) ^ 3 + q ^ 2 + q) * (q + 1) := by
  rw [h.DD_eq subset_rfl, h.card_eq]
  simp_rw [h.deg_eq]
  rw [sum_const, card_univ, nsmul_eq_mul, h.cardX]; ring

lemma sum_one_pairs (h : Cfg2 q 𝓑) :
    ∑ _p ∈ pairs X, (1 : ℤ) = ((q : ℤ) ^ 3 + q ^ 2 + q) * ((q : ℤ) ^ 3 + q ^ 2 + q - 1) := by
  rw [sum_pairs_eq fun _ _ => 1]
  simp_rw [sum_const, nsmul_eq_mul, mul_one, h.card_erase_univ]
  rw [sum_const, card_univ, nsmul_eq_mul, h.cardX]

/-- `2 F = v (q + 1)`. -/
lemma sum_f_pairs (h : Cfg2 q 𝓑) :
    ∑ p ∈ pairs X, f q 𝓑 p.1 p.2 = ((q : ℤ) ^ 3 + q ^ 2 + q) * (q + 1) := by
  rw [sum_pairs_eq (f q 𝓑)]
  simp_rw [h.sum_f]
  rw [sum_const, card_univ, nsmul_eq_mul, h.cardX]

/-- The signed count of the note, as an identity. -/
theorem sum_dd (h : Cfg2 q 𝓑) :
    ∑ p ∈ pairs X, dd q 𝓑 p.1 p.2
      = ∑ p ∈ pairs X, ((q : ℤ) + 1) * (q + 2) * f q 𝓑 p.1 p.2
        + ∑ r ∈ 𝓑.offDiag, exc2 q r.1 r.2 := by
  have h1 := sum_pairs_Q 𝓑 fun r => D q r.1 r.2
  have h2 : ∑ r ∈ 𝓑.offDiag, exc2 q r.1 r.2
      = ∑ r ∈ 𝓑 ×ˢ 𝓑, if r.1 = r.2 then 0 else exc2 q r.1 r.2 := by
    rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
    simp only [ite_true, sum_const_zero, zero_add]
    exact sum_congr rfl fun r hr => by rw [ite_eq_right (mem_offDiag.1 hr).2.2]
  have h3 : ∑ r ∈ 𝓑 ×ˢ 𝓑, (#(r.1 ∩ r.2) : ℤ) * (#(r.1 ∩ r.2) - 1) * D q r.1 r.2
      = ((q : ℤ) + 1) * (q + 2) * DD q 𝓑
        + ∑ r ∈ 𝓑 ×ˢ 𝓑, if r.1 = r.2 then 0 else exc2 q r.1 r.2 := by
    rw [DD, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    unfold D exc2
    split_ifs <;> ring
  unfold dd
  rw [← mul_sum, h.sum_f_pairs, ← h.DD_all, h2, ← h3, ← h1]
  rfl

/-- `d_p` in terms of the multiplicities of the points. -/
lemma dd_eq (h : Cfg2 q 𝓑) {x y : X} (hxy : x ≠ y) :
    dd q 𝓑 x y = G 𝓑 x y - ((q : ℤ) - 1) * ((f q 𝓑 x y + (q + 1)) * (f q 𝓑 x y + q)) := by
  have hl : (#(Q 𝓑 x y) : ℤ) = f q 𝓑 x y + (q + 1) := by unfold f; ring
  have hx : cnt (Q 𝓑 x y) x = #(Q 𝓑 x y) := by
    rw [cnt, filter_true_of_mem fun B hB => (mem_Q.1 hB).2.1]
  have hy : cnt (Q 𝓑 x y) y = #(Q 𝓑 x y) := by
    rw [cnt, filter_true_of_mem fun B hB => (mem_Q.1 hB).2.2]
  have h1 : ∑ z, (cnt (Q 𝓑 x y) z : ℤ) ^ 2 = 2 * (#(Q 𝓑 x y) : ℤ) ^ 2
      + ∑ z ∈ others x y, (cnt (Q 𝓑 x y) z : ℤ) ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ x),
      ← add_sum_erase _ _ (show y ∈ univ.erase x by simp [hxy.symm]), hx, hy, others]
    ring
  have h2 : ∑ z ∈ others x y, (cnt (Q 𝓑 x y) z : ℤ) ^ 2
      = G 𝓑 x y + ∑ z ∈ others x y, (cnt (Q 𝓑 x y) z : ℤ) := by
    rw [G, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold g; ring
  rw [dd, h.DD_eq (show Q 𝓑 x y ⊆ 𝓑 from filter_subset _ _), h1, h2, h.sum_mu hxy, hl]
  ring

/-- The bound of the note from the positive semidefinite form:
`2 (f W - d_p) ≥ (f - 1) (q + 1) ^ 2`. -/
lemma dd_le (h : Cfg2 q 𝓑) (x y : X) :
    dd q 𝓑 x y ≤ ((q : ℤ) + 1) * (q + 2) * f q 𝓑 x y - (f q 𝓑 x y - 1) * (q + 1) ^ 2 := by
  have h1 := h.DD_le (T := Q 𝓑 x y) (filter_subset _ _)
  have hl : (#(Q 𝓑 x y) : ℤ) = f q 𝓑 x y + (q + 1) := by unfold f; ring
  rw [hl] at h1
  unfold dd
  linarith

end Cfg2

end TripleCoverings
