/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 4.4 of the note: the five local bounds for a positive pair `p = {x, y}`.
`charge` is twice the bound for `J_p`, `G` is `2 H_p`, and `bigU q f = 2 q U_f`.
-/
import TripleCoverings.Charging

namespace TripleCoverings

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

/-- The budget at `x` without the point `y`: `∑_{z ≠ y} f_{xz} = q - f`. -/
lemma sum_f_others (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) :
    ∑ z ∈ others x y, f q 𝓑 x z = q - f q 𝓑 x y := by
  have h1 := h.sum_f x
  rw [← add_sum_erase _ _ (show y ∈ univ.erase x by simp [hxy.symm])] at h1
  unfold others
  linarith

lemma f_others_nonneg (h : Cfg q 𝓑) {x y z : X} (hz : z ∈ others x y) : 0 ≤ f q 𝓑 x z :=
  h.f_nonneg (mem_others.1 hz).2.symm

/-- `2 H_p ≤ (q + 1) D_f + (q + f) (q - f)`. -/
lemma G_le_outside (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) :
    G 𝓑 x y ≤ (q + 1) * (q * ((q : ℤ) - 1) + ((q : ℤ) ^ 2 + q - 2) * f q 𝓑 x y)
      + (q + f q 𝓑 x y) * (q - f q 𝓑 x y) := by
  rw [← h.sum_g hxy, ← h.sum_f_others hxy, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  have h0 := h.g_nonneg hxy hz
  have h1 := g_le q 𝓑 x y z
  have h2 := g_sub_le q 𝓑 x y z
  have h3 := h.f_others_nonneg hz
  have hq := h.hqz
  have hf := h.f_nonneg hxy
  rcases le_or_gt (g 𝓑 x y z) q with h4 | h4
  · have h5 : g 𝓑 x y z * (g 𝓑 x y z - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
    have h6 : 0 ≤ (q + f q 𝓑 x y) * f q 𝓑 x z := mul_nonneg (by linarith) h3
    linarith
  · have h5 : g 𝓑 x y z * (g 𝓑 x y z - q) ≤ (q + f q 𝓑 x y) * f q 𝓑 x z :=
      mul_le_mul h1 h2 (by linarith) (by linarith)
    linarith

/-- Outside, `2 ≤ f ≤ q`. -/
theorem local_outside (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (hf : 2 ≤ f q 𝓑 x y) :
    q * G 𝓑 x y < bigU q (f q 𝓑 x y) := by
  have hq := h.hqz
  have h1 := mul_le_mul_of_nonneg_left (h.G_le_outside hxy) (show (0 : ℤ) ≤ q by linarith)
  refine lt_of_le_of_lt h1 ?_
  generalize f q 𝓑 x y = t at *
  generalize (q : ℤ) = r at *
  obtain ⟨a, rfl⟩ : ∃ a, t = a + 2 := ⟨t - 2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 3 := ⟨r - 3, by ring⟩
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  rw [← sub_pos]
  unfold bigU
  ring_nf
  positivity

/-- Points of a core set, and the other points, for a pair inside the core set. -/
lemma g_inside (h : Cfg q 𝓑) {x y : X} {S : Finset X} (hS : IsCore q 𝓑 S)
    (hx : x ∈ S) (hy : y ∈ S) (z : X) :
    (z ∈ S → (q : ℤ) ≤ g 𝓑 x y z) ∧ (z ∉ S → g 𝓑 x y z ≤ f q 𝓑 x y) := by
  have hsub : through 𝓑 S ⊆ Q 𝓑 x y := through_subset_Q hx hy
  have hT := core_card_through hS
  constructor
  · intro hz
    have : #(through 𝓑 S) ≤ cnt (Q 𝓑 x y) z :=
      card_le_card fun B hB => mem_filter.2 ⟨hsub hB, (mem_through.1 hB).2 hz⟩
    unfold g; omega
  · intro hz
    have h1 := h.core_out hS hz
    have h2 : cnt (Q 𝓑 x y) z ≤ cnt (through 𝓑 S) z + #(Q 𝓑 x y \ through 𝓑 S) := by
      refine (card_le_card fun B hB => ?_).trans (card_union_le _ _)
      obtain ⟨hB, hz⟩ := mem_filter.1 hB
      by_cases hB' : B ∈ through 𝓑 S
      · exact mem_union_left _ (mem_filter.2 ⟨hB', hz⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨hB, hB'⟩)
    have h3 := card_sdiff_add_card_eq_card hsub
    unfold g f; omega

/-- A core set has `q - 1` points besides `x` and `y`. -/
lemma card_others_core {x y : X} (hxy : x ≠ y) {S : Finset X} (hS : IsCore q 𝓑 S)
    (hx : x ∈ S) (hy : y ∈ S) : (#{z ∈ others x y | z ∈ S} : ℤ) = q - 1 := by
  have hc : #S = q + 1 := by obtain ⟨_, _, _, _, _, hc⟩ := hS; exact hc
  have e : {z ∈ others x y | z ∈ S} = (S.erase x).erase y := by
    ext z; simp only [mem_filter, mem_others, mem_erase]; tauto
  have h1 := card_erase_add_one (mem_erase.2 ⟨hxy.symm, hy⟩)
  have h2 := card_erase_add_one hx
  rw [e]; omega

/-- Inside, `2 ≤ f < q`; here `J_p ≤ B`. -/
theorem local_inside (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (hf : 2 ≤ f q 𝓑 x y)
    (hfq : f q 𝓑 x y < q) {S : Finset X} (hS : IsCore q 𝓑 S) (hx : x ∈ S) (hy : y ∈ S) :
    q * (G 𝓑 x y + ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + q - 2)) < bigU q (f q 𝓑 x y) := by
  have hq := h.hqz
  have h1 : G 𝓑 x y ≤ (f q 𝓑 x y + 1)
        * (q * ((q : ℤ) - 1) + ((q : ℤ) ^ 2 + q - 2) * f q 𝓑 x y)
      + (((q : ℤ) - 1) * (q * (q - f q 𝓑 x y)) + 2 * q * (q - f q 𝓑 x y)) := by
    have e1 : ((q : ℤ) - 1) * (q * (q - f q 𝓑 x y))
        = ∑ z ∈ others x y, if z ∈ S then (q : ℤ) * (q - f q 𝓑 x y) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_others_core hxy hS hx hy]
    have e2 : 2 * (q : ℤ) * (q - f q 𝓑 x y) = ∑ z ∈ others x y, 2 * (q : ℤ) * f q 𝓑 x z := by
      rw [← mul_sum, h.sum_f_others hxy]
    rw [e1, e2, ← h.sum_g hxy, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have h0 := h.g_nonneg hxy hz
    have h1 := g_le q 𝓑 x y z
    have h2 := g_sub_le q 𝓑 x y z
    have h3 := h.f_others_nonneg hz
    obtain ⟨h4, h5⟩ := h.g_inside hS hx hy z
    split_ifs with hzS
    · -- `g = q + d` with `0 ≤ d ≤ f` and `d ≤ f_{xz}`
      have h4 := h4 hzS
      obtain ⟨d, hd⟩ : ∃ d, g 𝓑 x y z = q + d := ⟨g 𝓑 x y z - q, by ring⟩
      rw [hd] at h1 h2 h4 ⊢
      have hd0 : 0 ≤ d := by linarith
      have h6 : d * d ≤ d * f q 𝓑 x y := mul_le_mul_of_nonneg_left (by linarith) hd0
      have h7 : 2 * (q : ℤ) * d ≤ 2 * q * f q 𝓑 x z :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    · have h6 : g 𝓑 x y z * (g 𝓑 x y z - f q 𝓑 x y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h0 (by linarith [h5 hzS])
      have h7 : 0 ≤ 2 * (q : ℤ) * f q 𝓑 x z := by positivity
      linarith
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1
    (((q : ℤ) - 1) * ((q : ℤ) ^ 2 + q - 2))) (show (0 : ℤ) ≤ q by linarith)
  refine lt_of_le_of_lt h2 ?_
  generalize f q 𝓑 x y = t at *
  generalize (q : ℤ) = r at *
  obtain ⟨a, rfl⟩ : ∃ a, t = a + 2 := ⟨t - 2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = a + b + 3 := ⟨r - a - 3, by ring⟩
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  rw [← sub_pos]
  unfold bigU
  ring_nf
  positivity

/-- Inside, `f = q`; here `J_p ≤ 2 B`. The margin is `q (q - 1) (q - 3)`, zero only for `q = 3`. -/
theorem local_inside_top (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (hf : f q 𝓑 x y = q) :
    q * (G 𝓑 x y + 2 * (((q : ℤ) - 1) * ((q : ℤ) ^ 2 + q - 2)) + q * (q - 1) * (q - 3))
      ≤ bigU q (f q 𝓑 x y) := by
  have hq := h.hqz
  have h1 := mul_le_mul_of_nonneg_left (h.G_le_outside hxy) (show (0 : ℤ) ≤ q by linarith)
  rw [hf] at h1 ⊢
  unfold bigU
  linarith

/-- Outside, `f = 1`: if `g_{pz} ≥ q` and at least `q - 2` points lie in all blocks through `p`,
then `xz` is positive. Otherwise the common set of `xz` is a core set that contains `p`. -/
lemma f_pos_of_outside (h : Cfg q 𝓑) {x y : X} (hf : f q 𝓑 x y = 1)
    (hout : ∀ S, IsCore q 𝓑 S → x ∈ S → y ∉ S)
    (ha : q ≤ #(common 𝓑 x y)) {z : X} (hz : z ∈ others x y) (hg : (q : ℤ) ≤ g 𝓑 x y z) :
    1 ≤ f q 𝓑 x z := by
  have hxz := (mem_others.1 hz).2.symm
  by_contra hcon
  have ht : f q 𝓑 x z = 0 := le_antisymm (by omega) (h.f_nonneg hxz)
  have h1 := g_sub_le q 𝓑 x y z
  have hg' : g 𝓑 x y z = q := by omega
  -- all blocks through `x, z` contain `y`
  have hsub : ({B ∈ Q 𝓑 x y | z ∈ B} : Finset (Finset X)) ⊆ Q 𝓑 x z := fun B hB => by
    simp only [mem_filter, mem_Q] at hB ⊢; tauto
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_Q_of_tight ht]
    change q + 1 ≤ cnt (Q 𝓑 x y) z
    unfold g at hg'; omega)
  have hQ : Q 𝓑 x z ⊆ Q 𝓑 x y := by rw [← heq]; exact filter_subset _ _
  -- so they contain all points common to the blocks through `x, y`
  have hzc : z ∉ common 𝓑 x y := by rw [mem_common_iff q, hf, hg']; omega
  have hins : insert z (common 𝓑 x y) ⊆ common 𝓑 x z := by
    refine insert_subset (right_mem_common 𝓑 x z) fun w hw => ?_
    rw [mem_common] at hw ⊢
    exact fun B hB => hw B (hQ hB)
  have h2 := card_le_card hins
  rw [card_insert_of_notMem hzc] at h2
  have h3 := h.card_common_le hxz ht
  exact hout _ ⟨x, z, hxz, ht, rfl, by omega⟩ (left_mem_common 𝓑 x z)
    (hins (mem_insert_of_mem (right_mem_common 𝓑 x y)))

/-- Outside, `f = 1`. -/
theorem local_outside_one (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (hf : f q 𝓑 x y = 1)
    (hout : ∀ S, IsCore q 𝓑 S → x ∈ S → y ∉ S) :
    q * G 𝓑 x y < bigU q (f q 𝓑 x y) := by
  have hq := h.hqz
  have hq0 : (0 : ℤ) ≤ q := by linarith
  have hcard := card_common q 𝓑 hxy
  have hD := h.sum_g hxy
  rw [hf] at hD hcard
  rcases Nat.lt_or_ge #(common 𝓑 x y) q with ha | ha
  · -- at most `q - 3` points in all blocks through the pair
    have h1 : G 𝓑 x y ≤ (q + 1) * (q * ((q : ℤ) - 1) + ((q : ℤ) ^ 2 + q - 2) * 1)
        + (q - 3) * (q + 1) := by
      have e1 : (#{z ∈ others x y | g 𝓑 x y z = q + 1} : ℤ) * (q + 1)
          = ∑ z ∈ others x y, if g 𝓑 x y z = q + 1 then (q : ℤ) + 1 else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h2 : (#{z ∈ others x y | g 𝓑 x y z = q + 1} : ℤ) * (q + 1) ≤ (q - 3) * (q + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by linarith)
      refine le_trans ?_ (add_le_add_right h2 _)
      rw [e1, ← hD, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun z hz => ?_
      have h0 := h.g_nonneg hxy hz
      have h3 := g_le q 𝓑 x y z
      rw [hf] at h3
      split_ifs with hz'
      · rw [hz']; linarith
      · have h4 : g 𝓑 x y z ≤ q := by omega
        have h5 : g 𝓑 x y z * (g 𝓑 x y z - q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
        linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hq0
    rw [hf]
    unfold bigU
    nlinarith
  · -- at least `q - 2` such points
    have h1 : G 𝓑 x y ≤ q * (q * ((q : ℤ) - 1) + ((q : ℤ) ^ 2 + q - 2) * 1)
        + 2 * (q + 1) * (q - 1) := by
      have e1 := h.sum_f_others hxy
      rw [hf] at e1
      rw [← hD, ← e1, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun z hz => ?_
      have h0 := h.g_nonneg hxy hz
      have h3 := g_le q 𝓑 x y z
      rw [hf] at h3
      have h4 := h.f_others_nonneg hz
      rcases lt_or_ge (g 𝓑 x y z) q with h5 | h5
      · have h6 : g 𝓑 x y z * (g 𝓑 x y z + 1 - q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
        have h7 : 0 ≤ 2 * ((q : ℤ) + 1) * f q 𝓑 x z := mul_nonneg (by linarith) h4
        linarith
      · have h6 := h.f_pos_of_outside hf hout ha hz h5
        have h7 : g 𝓑 x y z * (g 𝓑 x y z + 1 - q) ≤ (q + 1) * 2 :=
          mul_le_mul h3 (by linarith) (by linarith) (by linarith)
        have h8 : 2 * ((q : ℤ) + 1) * 1 ≤ 2 * (q + 1) * f q 𝓑 x z :=
          mul_le_mul_of_nonneg_left h6 (by linarith)
        linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hq0
    rw [hf]
    unfold bigU
    nlinarith

/-- Inside, `f = 1`; here `J_p ≤ (q - 1) t_Q` for the only core set that contains the pair. -/
theorem local_inside_one (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (hf : f q 𝓑 x y = 1)
    {S : Finset X} (hS : IsCore q 𝓑 S) (hx : x ∈ S) (hy : y ∈ S) :
    q * (G 𝓑 x y + ((q : ℤ) - 1) * tau q 𝓑 S) < bigU q (f q 𝓑 x y) := by
  have hq := h.hqz
  have hsub : through 𝓑 S ⊆ Q 𝓑 x y := through_subset_Q hx hy
  have hT := core_card_through hS
  -- the one block `E` through the pair outside the core
  obtain ⟨E, hE⟩ : ∃ E, Q 𝓑 x y \ through 𝓑 S = {E} := by
    rw [← card_eq_one]
    have h3 := card_sdiff_add_card_eq_card hsub
    unfold f at hf; omega
  have hEm : E ∈ Q 𝓑 x y \ through 𝓑 S := by rw [hE]; exact mem_singleton_self E
  obtain ⟨hEQ, hET⟩ := mem_sdiff.1 hEm
  obtain ⟨hEB, hxE, hyE⟩ := mem_Q.1 hEQ
  have hQ : Q 𝓑 x y = insert E (through 𝓑 S) := by
    rw [← sdiff_union_of_subset hsub, hE]; rfl
  -- the entries
  have hg : ∀ z, g 𝓑 x y z = (if z ∈ S then (q : ℤ) else 0) + if z ∈ E then 1 else 0 := by
    intro z
    have e : cnt (Q 𝓑 x y) z = cnt (through 𝓑 S) z + if z ∈ E then 1 else 0 := by
      unfold cnt
      rw [hQ, filter_insert]
      split_ifs
      · rw [card_insert_of_notMem fun hc => hET (mem_filter.1 hc).1]
      · rfl
    have e2 : cnt (through 𝓑 S) z = if z ∈ S then q + 1 else 1 := by
      split_ifs with hz
      · rw [cnt, filter_true_of_mem fun B hB => (mem_through.1 hB).2 hz, hT]
      · exact h.core_out hS hz
    unfold g
    rw [e, e2]
    split_ifs <;> push_cast <;> ring
  set n := #{z ∈ others x y | z ∈ S ∧ z ∈ E} with hn
  have hcE : (#{z ∈ others x y | z ∈ E} : ℤ) = (q : ℤ) ^ 2 + q - 2 := by
    have e : {z ∈ others x y | z ∈ E} = (E.erase x).erase y := by
      ext z; simp only [mem_filter, mem_others, mem_erase]; tauto
    have h1 := card_erase_add_one (mem_erase.2 ⟨hxy.symm, hyE⟩)
    have h2 := card_erase_add_one hxE
    have h3 := h.size E hEB
    have h4 : (#((E.erase x).erase y) : ℤ) + 2 = #E := by omega
    rw [e]
    rw [h3] at h4
    push_cast at h4
    linarith
  have hG : G 𝓑 x y = ((q : ℤ) - 1) * (q * (q + 1)) + ((q : ℤ) ^ 2 + q - 2) * 2
      + n * (2 * q) := by
    have e : ∀ (A : Finset X) (c : ℤ), (#A : ℤ) * c = ∑ _z ∈ A, c := fun A c => by
      rw [sum_const, nsmul_eq_mul]
    rw [← card_others_core hxy hS hx hy, ← hcE, hn, e, e, e, sum_filter, sum_filter, sum_filter,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [hg z]
    by_cases h1 : z ∈ S <;> by_cases h2 : z ∈ E <;> simp [h1, h2]; ring
  -- all pairs in `S ∩ E` are positive
  have hcSE : #(S ∩ E) = n + 2 := by
    have e : {z ∈ others x y | z ∈ S ∧ z ∈ E} = ((S ∩ E).erase x).erase y := by
      ext z; simp only [mem_filter, mem_others, mem_erase, mem_inter]; tauto
    have hx' : x ∈ S ∩ E := mem_inter.2 ⟨hx, hxE⟩
    have hy' : y ∈ S ∩ E := mem_inter.2 ⟨hy, hyE⟩
    have h1 := card_erase_add_one (mem_erase.2 ⟨hxy.symm, hy'⟩)
    have h2 := card_erase_add_one hx'
    rw [hn, e]; omega
  have htau := tau_add_le (T := S ∩ E) hS inter_subset_left (by
    intro a ha b hb _ h0
    rw [mem_inter] at ha hb
    exact hET (core_Q_eq hS ha.1 hb.1 h0 ▸ mem_Q.2 ⟨hEB, ha.2, hb.2⟩))
  rw [hcSE] at htau
  push_cast at htau
  -- `q h - (q - 1) binom (h + 2) 2` is largest for `h = 0`
  have hkey : (n : ℤ) * (2 * q) ≤ (q - 1) * (n * (n + 3)) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hpos
      have h2 : 2 * (q : ℤ) ≤ (q - 1) * (n + 3) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ n by linarith)
      linarith
  have h1 : ((q : ℤ) - 1) * tau q 𝓑 S ≤ (q - 1) * (q * (q + 1) - (n + 2) * (n + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : G 𝓑 x y + ((q : ℤ) - 1) * tau q 𝓑 S
      ≤ ((q : ℤ) - 1) * (q * (q + 1)) + ((q : ℤ) ^ 2 + q - 2) * 2
        + (q - 1) * (q * (q + 1) - 2) := by
    rw [hG]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ q by linarith)
  rw [hf]
  unfold bigU
  nlinarith

/-- Step 9: the local bound. It is strict except possibly for `q = 3`, `f = 3` inside a core. -/
theorem local_bound (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (hf : 0 < f q 𝓑 x y) :
    q * (G 𝓑 x y + charge q 𝓑 x y) < bigU q (f q 𝓑 x y) ∨
      (q * (G 𝓑 x y + charge q 𝓑 x y) ≤ bigU q (f q 𝓑 x y) ∧ q = 3 ∧ f q 𝓑 x y = 3 ∧
        ∃ S, IsCore q 𝓑 S ∧ x ∈ S ∧ y ∈ S) := by
  have hq := h.hqz
  have hq0 : (0 : ℤ) ≤ q := by linarith
  have hfq := h.f_le hxy
  have hmem : ∀ S, S ∈ {S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} ↔ IsCore q 𝓑 S ∧ x ∈ S ∧ y ∈ S := by
    intro S; rw [mem_filter, mem_cores]
  have hterm : ∀ S ∈ {S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S},
      ((q : ℤ) - 1) * tau q 𝓑 S ≤ (q - 1) * ((q : ℤ) ^ 2 + q - 2) := fun S hS =>
    mul_le_mul_of_nonneg_left (h.tau_le ((hmem S).1 hS).1) (by linarith)
  rcases eq_empty_or_nonempty {S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} with he | ⟨S, hS⟩
  · -- outside
    left
    have h0 : charge q 𝓑 x y = 0 := by rw [charge, he, sum_empty]
    rw [h0, add_zero]
    rcases eq_or_lt_of_le (show 1 ≤ f q 𝓑 x y by omega) with h1 | h1
    · refine h.local_outside_one hxy h1.symm fun S hS hx hy => ?_
      have := (hmem S).2 ⟨hS, hx, hy⟩
      rw [he] at this
      exact notMem_empty _ this
    · exact h.local_outside hxy (by omega)
  · obtain ⟨hc, hx, hy⟩ := (hmem S).1 hS
    rcases lt_or_eq_of_le hfq with hlt | htop
    · -- inside, `f < q`: only one core
      left
      have h0 : charge q 𝓑 x y = ((q : ℤ) - 1) * tau q 𝓑 S := by
        rw [charge, ← sum_singleton (fun S => ((q : ℤ) - 1) * tau q 𝓑 S) S]
        congr 1
        refine eq_singleton_iff_unique_mem.2 ⟨hS, fun S' hS' => ?_⟩
        obtain ⟨hc', hx', hy'⟩ := (hmem S').1 hS'
        exact h.core_unique hc' hc hx' hy' hx hy hlt
      rw [h0]
      rcases eq_or_lt_of_le (show 1 ≤ f q 𝓑 x y by omega) with h1 | h1
      · exact h.local_inside_one hxy h1.symm hc hx hy
      · refine lt_of_le_of_lt ?_ (h.local_inside hxy (by omega) hlt hc hx hy)
        exact mul_le_mul_of_nonneg_left (by linarith [hterm S hS]) hq0
    · -- inside, `f = q`: at most two cores
      have hcard : #{S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} ≤ 2 := by
        by_contra! hcon
        obtain ⟨S₁, S₂, S₃, m₁, m₂, m₃, h12, h13, h23⟩ := two_lt_card_iff.1 hcon
        obtain ⟨c₁, x₁, y₁⟩ := (hmem _).1 m₁
        obtain ⟨c₂, x₂, y₂⟩ := (hmem _).1 m₂
        obtain ⟨c₃, x₃, y₃⟩ := (hmem _).1 m₃
        exact h.core_not_three c₁ c₂ c₃ h12 h13 h23 hxy x₁ y₁ x₂ y₂ x₃ y₃
      have h0 : charge q 𝓑 x y ≤ 2 * (((q : ℤ) - 1) * ((q : ℤ) ^ 2 + q - 2)) := by
        refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ?_
        exact mul_nonneg (by linarith) (by nlinarith)
      have h1 := h.local_inside_top hxy htop
      have h2 := mul_le_mul_of_nonneg_left (add_le_add_right h0 (G 𝓑 x y)) hq0
      rcases eq_or_lt_of_le h.hq with h3 | h3
      · right
        subst h3
        refine ⟨?_, rfl, by rw [htop]; rfl, S, hc, hx, hy⟩
        push_cast at h1 h2 ⊢
        linarith
      · left
        have h4 : (4 : ℤ) ≤ q := by exact_mod_cast h3
        have h5 : 0 < (q : ℤ) * (q * (q - 1) * (q - 3)) := by
          have h6 : (0 : ℤ) < q - 1 := by linarith
          have h7 : (0 : ℤ) < q - 3 := by linarith
          positivity
        linarith

end Cfg

end TripleCoverings
