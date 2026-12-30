/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 5.3 of the note, tight pairs that are not in a core ("ordinary" pairs), and the special
argument for them in the case `q = 3` (Section 5.5).
-/
import TripleCoverings.TwoTight

namespace TripleCoverings

open Finset

section Lists

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- A sum of squares of nonnegative integers is at most the square of the sum. -/
lemma sum_sq_le_sq (R : Finset ι) (a : ι → ℤ) (h0 : ∀ i ∈ R, 0 ≤ a i) :
    ∑ i ∈ R, a i ^ 2 ≤ (∑ i ∈ R, a i) ^ 2 := by
  rw [sq (∑ i ∈ R, a i), sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum h0 hi) (h0 i hi)

/-- Entries in `[0, q - 1]` with sum `q + 1` have `∑ a ^ 2 ≤ (q - 1) ^ 2 + 2 ^ 2`. -/
lemma sum_sq_le_max (R : Finset ι) (a : ι → ℤ) (q : ℤ) (hq : 3 ≤ q) (h0 : ∀ i ∈ R, 0 ≤ a i)
    (h1 : ∀ i ∈ R, a i ≤ q - 1) (hs : ∑ i ∈ R, a i = q + 1) :
    ∑ i ∈ R, a i ^ 2 ≤ (q - 1) ^ 2 + 4 := by
  by_cases hex : ∃ i ∈ R, 2 ≤ a i
  · obtain ⟨i, hi, h2⟩ := hex
    have h3 := sum_sq_le_sq (R.erase i) a fun j hj => h0 j (mem_of_mem_erase hj)
    have h4 : ∑ j ∈ R.erase i, a j = q + 1 - a i := by
      rw [← hs, ← add_sum_erase _ _ hi]; ring
    rw [h4] at h3
    rw [← add_sum_erase _ _ hi]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (h1 i hi))]
  · push Not at hex
    have h3 : ∑ i ∈ R, a i ^ 2 ≤ ∑ i ∈ R, a i := sum_le_sum fun i hi => by
      have h4 := h0 i hi
      have h5 := hex i hi
      nlinarith
    rw [hs] at h3
    nlinarith

end Lists

variable {X : Type*} [DecidableEq X] [Fintype X]

namespace Cfg2

variable {q : ℕ} {𝓑 : Finset (Finset X)}

/-- The value of `G` for a tight pair: `n` entries equal `q`, the set `R` holds the others. -/
lemma tight_G (h : Cfg2 q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0) :
    G 𝓑 x y = (#{z ∈ others x y | g 𝓑 x y z = q} : ℤ) * (q * (q + 1))
      + q * (q * (q - 1) + 1 - (#{z ∈ others x y | g 𝓑 x y z = q} : ℤ) * q)
      - ∑ z ∈ others x y with ¬ g 𝓑 x y z = q, g 𝓑 x y z * (q - 1 - g 𝓑 x y z) := by
  have h1 := h.tight_split hxy ht
  have e1 : ∑ z ∈ others x y with g 𝓑 x y z = q, g 𝓑 x y z * (g 𝓑 x y z + 1)
      = #{z ∈ others x y | g 𝓑 x y z = q} • ((q : ℤ) * (q + 1)) :=
    sum_eq_card_nsmul fun z hz => by rw [(mem_filter.1 hz).2]
  have e2 : ∑ z ∈ others x y with ¬ g 𝓑 x y z = q, g 𝓑 x y z * (g 𝓑 x y z + 1)
      = q * ∑ z ∈ others x y with ¬ g 𝓑 x y z = q, g 𝓑 x y z
        - ∑ z ∈ others x y with ¬ g 𝓑 x y z = q, g 𝓑 x y z * (q - 1 - g 𝓑 x y z) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  rw [G, ← sum_filter_add_sum_filter_not _ fun z => g 𝓑 x y z = q, e1, e2, nsmul_eq_mul, ← h1]
  ring

lemma tight_entries (h : Cfg2 q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0) :
    ∀ z ∈ {z ∈ others x y | ¬ g 𝓑 x y z = q}, 0 ≤ g 𝓑 x y z ∧ g 𝓑 x y z ≤ q - 1 :=
  fun z hz => by
    have hz' := mem_filter.1 hz
    have h3 := g_le q 𝓑 x y z
    rw [ht, add_zero] at h3
    exact ⟨h.g_nonneg hxy hz'.1, Int.le_sub_one_of_lt (lt_of_le_of_ne h3 hz'.2)⟩

/-- Inequality (9) of the note: an ordinary tight pair has `d_p ≤ 3 - q`, here `2 d_p ≤ 6 - 2 q`.

The proof differs from the note, which compares partial sums of sorted lists. -/
theorem dd_ordinary (h : Cfg2 q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0)
    (hc : #(common 𝓑 x y) ≠ q + 1) : dd q 𝓑 x y ≤ 6 - 2 * q := by
  have hq := h.hqz
  have h1 := h.tight_split hxy ht
  have h2 := h.card_common_le hxy ht
  have hG := h.tight_G hxy ht
  have hb := h.tight_entries hxy ht
  rw [card_common q 𝓑 hxy, ht, add_zero] at hc h2
  rw [h.dd_eq hxy, ht]
  set R := {z ∈ others x y | ¬ g 𝓑 x y z = q} with hR
  set n := #{z ∈ others x y | g 𝓑 x y z = q} with hn
  have hnq : (n : ℤ) ≤ q - 2 := by omega
  have hnn : ∀ z ∈ R, 0 ≤ g 𝓑 x y z * (q - 1 - g 𝓑 x y z) := fun z hz =>
    mul_nonneg (hb z hz).1 (by linarith [(hb z hz).2])
  set E := ∑ z ∈ R, g 𝓑 x y z * (q - 1 - g 𝓑 x y z) with hE
  have hE0 : 0 ≤ E := sum_nonneg hnn
  have key : (q : ℤ) * (n + 4 - q) - 6 ≤ E := by
    rcases eq_or_lt_of_le hnq with hn2 | hn2
    · -- `n = q - 2`: the other entries have sum `q + 1`
      have hs : ∑ z ∈ R, g 𝓑 x y z = q + 1 := by rw [hn2] at h1; linarith
      have h3 := sum_sq_le_max R (fun z => g 𝓑 x y z) q hq (fun z hz => (hb z hz).1)
        (fun z hz => (hb z hz).2) hs
      have h4 : E = (q - 1) * ∑ z ∈ R, g 𝓑 x y z - ∑ z ∈ R, g 𝓑 x y z ^ 2 := by
        rw [hE, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun z _ => by ring
      rw [hs] at h4
      rw [h4, hn2]
      nlinarith
    · by_cases hn3 : (n : ℤ) = q - 3
      · -- `n = q - 3`: the sum `2 (q - 1) + 3` is not a multiple of `q - 1`
        by_cases hq6 : (q : ℤ) ≤ 6
        · rw [hn3]; nlinarith
        · obtain ⟨z, hz, hz0, hz1⟩ : ∃ z ∈ R, g 𝓑 x y z ≠ 0 ∧ g 𝓑 x y z ≠ q - 1 := by
            by_contra! hcon
            have hdvd : ((q : ℤ) - 1) ∣ ∑ z ∈ R, g 𝓑 x y z := dvd_sum fun z hz => by
              by_cases e : g 𝓑 x y z = 0
              · rw [e]; exact dvd_zero _
              · rw [hcon z hz e]
            have e : ∑ z ∈ R, g 𝓑 x y z = ((q : ℤ) - 1) * 2 + 3 := by
              rw [hn3] at h1; linarith
            rw [e, dvd_add_right (dvd_mul_right _ _)] at hdvd
            have := Int.le_of_dvd (by norm_num) hdvd
            linarith
          have h3 : g 𝓑 x y z * (q - 1 - g 𝓑 x y z) ≤ E := single_le_sum hnn hz
          have h4 := hb z hz
          have h5 : 1 ≤ g 𝓑 x y z := by omega
          have h6 : g 𝓑 x y z ≤ q - 2 := by omega
          have h7 : (q : ℤ) - 2 ≤ g 𝓑 x y z * (q - 1 - g 𝓑 x y z) := by nlinarith
          rw [hn3]
          linarith
      · have h3 : (n : ℤ) + 4 - q ≤ 0 := by omega
        have h4 : (q : ℤ) * (n + 4 - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h3
        linarith
  rw [hG]
  linarith

/-- The case `q = 3`: an ordinary pair with `d_p = 0` is impossible if any two blocks have at
least 4 common points. -/
theorem three_ordinary (h : Cfg2 q 𝓑) (hq : q = 3) {x y : X} (hxy : x ≠ y)
    (ht : f q 𝓑 x y = 0) (hc : #(common 𝓑 x y) ≠ q + 1) (hd : dd q 𝓑 x y = 0)
    (hs : ∀ B ∈ 𝓑, ∀ C ∈ 𝓑, B ≠ C → 0 ≤ D q B C) : False := by
  subst hq
  have hQsub : Q 𝓑 x y ⊆ 𝓑 := filter_subset _ _
  -- two blocks through the pair have exactly 4 common points
  have hs4 : ∀ B ∈ Q 𝓑 x y, ∀ C ∈ Q 𝓑 x y, B ≠ C → #(B ∩ C) = 4 := by
    have h0 : ∀ r ∈ Q 𝓑 x y ×ˢ Q 𝓑 x y, 0 ≤ D 3 r.1 r.2 := by
      intro r hr
      rw [mem_product] at hr
      by_cases e : r.1 = r.2
      · rw [D, ite_eq_left e]
      · exact hs _ (hQsub hr.1) _ (hQsub hr.2) e
    intro B hB C hC hBC
    have h1 := (sum_eq_zero_iff_of_nonneg h0).1 hd (B, C) (mem_product.2 ⟨hB, hC⟩)
    simp only [D, ite_eq_right hBC] at h1
    push_cast at h1
    omega
  -- the entries are `3, 2, 2`
  have h1 := h.tight_split hxy ht
  have h2 := h.card_common_le hxy ht
  have hG := h.tight_G hxy ht
  have hb := h.tight_entries hxy ht
  rw [card_common 3 𝓑 hxy, ht, add_zero] at hc h2
  rw [h.dd_eq hxy, ht] at hd
  set R := {z ∈ others x y | ¬ g 𝓑 x y z = (3 : ℕ)} with hR
  set n := #{z ∈ others x y | g 𝓑 x y z = (3 : ℕ)} with hn
  have hnn : ∀ z ∈ R, 0 ≤ g 𝓑 x y z * (((3 : ℕ) : ℤ) - 1 - g 𝓑 x y z) := fun z hz =>
    mul_nonneg (hb z hz).1 (by linarith [(hb z hz).2])
  set E := ∑ z ∈ R, g 𝓑 x y z * (((3 : ℕ) : ℤ) - 1 - g 𝓑 x y z) with hEd
  have hE0 : 0 ≤ E := sum_nonneg hnn
  clear_value E
  push_cast at h1 hG hd
  have hn1 : n = 1 := by omega
  have hE : E = 0 := by rw [hn1] at hG; push_cast at hG; omega
  rw [hEd] at hE
  have hent : ∀ z ∈ R, g 𝓑 x y z = if g 𝓑 x y z = 2 then 2 else 0 := by
    intro z hz
    have h3 := (sum_eq_zero_iff_of_nonneg hnn).1 hE z hz
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [h4]; norm_num
    · push_cast at h4
      rw [ite_eq_left (by linarith)]; linarith
  have h2c : #{z ∈ R | g 𝓑 x y z = 2} = 2 := by
    have h3 : ∑ z ∈ R, g 𝓑 x y z = #{z ∈ R | g 𝓑 x y z = 2} * 2 := by
      rw [sum_congr rfl hent, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [h3, hn1] at h1
    push_cast at h1
    omega
  obtain ⟨w, hw⟩ := card_eq_one.1 (hn ▸ hn1 : #{z ∈ others x y | g 𝓑 x y z = (3 : ℕ)} = 1)
  obtain ⟨a, b, hab, hR2⟩ := card_eq_two.1 h2c
  have hw' : w ∈ {z ∈ others x y | g 𝓑 x y z = (3 : ℕ)} := by rw [hw]; exact mem_singleton_self w
  have ha' : a ∈ {z ∈ R | g 𝓑 x y z = 2} := by rw [hR2]; simp
  have hb' : b ∈ {z ∈ R | g 𝓑 x y z = 2} := by rw [hR2]; simp
  obtain ⟨hwo, hwg⟩ := mem_filter.1 hw'
  obtain ⟨haR, hag⟩ := mem_filter.1 ha'
  obtain ⟨hbR, hbg⟩ := mem_filter.1 hb'
  have hao := (mem_filter.1 haR).1
  have hbo := (mem_filter.1 hbR).1
  rw [mem_others] at hwo hao hbo
  have hwa : w ≠ a := by rintro rfl; rw [hwg] at hag; norm_num at hag
  have hwb : w ≠ b := by rintro rfl; rw [hwg] at hbg; norm_num at hbg
  have hQc := Cfg.card_Q_of_tight ht
  have hwc : w ∈ common 𝓑 x y := by rw [mem_common_iff 3, ht, hwg]; norm_num
  -- two blocks through the pair contain both `a` and `b`
  have h3 : 1 < #({B ∈ Q 𝓑 x y | a ∈ B} ∩ {B ∈ Q 𝓑 x y | b ∈ B}) := by
    have e1 := card_union_add_card_inter {B ∈ Q 𝓑 x y | a ∈ B} {B ∈ Q 𝓑 x y | b ∈ B}
    have e2 := card_le_card (union_subset (filter_subset (a ∈ ·) (Q 𝓑 x y))
      (filter_subset (b ∈ ·) (Q 𝓑 x y)))
    have e3 : #{B ∈ Q 𝓑 x y | a ∈ B} = 3 := by unfold g cnt at hag; omega
    have e4 : #{B ∈ Q 𝓑 x y | b ∈ B} = 3 := by unfold g cnt at hbg; omega
    omega
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 h3
  simp only [mem_inter, mem_filter] at hA hB
  have h4 := hs4 A hA.1.1 B hB.1.1 hAB
  have h5 : ({x, y, w, a, b} : Finset X) ⊆ A ∩ B := by
    have hA' := mem_Q.1 hA.1.1
    have hB' := mem_Q.1 hB.1.1
    have hwA := mem_common.1 hwc A hA.1.1
    have hwB := mem_common.1 hwc B hB.1.1
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [mem_inter]
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hA'.2.1, hB'.2.1⟩
    · exact ⟨hA'.2.2, hB'.2.2⟩
    · exact ⟨hwA, hwB⟩
    · exact ⟨hA.1.2, hB.1.2⟩
    · exact ⟨hA.2.2, hB.2.2⟩
  have h6 : #({x, y, w, a, b} : Finset X) = 5 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair hab]
    · simp [hwa, hwb]
    · simp [hwo.1.symm, hao.1.symm, hbo.1.symm]
    · simp [hxy, hwo.2.symm, hao.2.symm, hbo.2.symm]
  have h7 := card_le_card h5
  omega

end Cfg2

end TripleCoverings
