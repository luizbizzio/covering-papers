/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 4.5 of the note: the contradiction, for `q ≥ 4` and for `q = 3`.
-/
import TripleCoverings.Local

namespace TripleCoverings

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

/-- The end of the case `q = 3`: a block through a pair of a core set, outside the core, meets the
four blocks of the core in at least 18 points, but at most 16 are allowed. -/
lemma three_false (h : Cfg q 𝓑) (hq : q = 3) {x y : X} (hxy : x ≠ y) (hf : f q 𝓑 x y = 3)
    {S : Finset X} (hS : IsCore q 𝓑 S) (hx : x ∈ S) (hy : y ∈ S)
    (hexc : ∀ r ∈ 𝓑.offDiag, exc q r.1 r.2 = 0) : False := by
  subst hq
  have hT := core_card_through hS
  -- a block `E` through `x, y` outside the core
  obtain ⟨E, hE, hET⟩ : ∃ E ∈ Q 𝓑 x y, E ∉ through 𝓑 S := by
    by_contra! hcon
    have := card_le_card hcon
    unfold f at hf
    push_cast at hf
    omega
  obtain ⟨hEB, hxE, hyE⟩ := mem_Q.1 hE
  -- upper bound
  have h1 : ∑ C ∈ through 𝓑 S, #(E ∩ C) ≤ 4 * 4 := by
    have : ∀ C ∈ through 𝓑 S, #(E ∩ C) ≤ 4 := fun C hC => by
      have hne : E ≠ C := fun e => hET (e ▸ hC)
      have := exc_eq_zero (hexc (E, C) (mem_offDiag.2 ⟨hEB, (mem_through.1 hC).1, hne⟩))
      simp only at this
      omega
    have := sum_le_card_nsmul _ _ 4 this
    rw [hT] at this
    simpa using this
  -- lower bound
  rw [← sum_cnt, ← sum_filter_add_sum_filter_not E fun z => z ∈ S] at h1
  have h2 : ∑ z ∈ E with z ∈ S, cnt (through 𝓑 S) z = #{z ∈ E | z ∈ S} • 4 := by
    refine sum_eq_card_nsmul fun z hz => ?_
    rw [cnt, filter_true_of_mem fun B hB => (mem_through.1 hB).2 (mem_filter.1 hz).2, hT]
  have h3 : ∑ z ∈ E with ¬ z ∈ S, cnt (through 𝓑 S) z = #{z ∈ E | ¬ z ∈ S} • 1 :=
    sum_eq_card_nsmul fun z hz => h.core_out hS (mem_filter.1 hz).2
  have h4 : 2 ≤ #{z ∈ E | z ∈ S} := by
    rw [← card_pair hxy]
    refine card_le_card fun z hz => ?_
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_filter.2 ⟨hxE, hx⟩
    · rw [mem_singleton.1 hz]; exact mem_filter.2 ⟨hyE, hy⟩
  have h5 := card_filter_add_card_filter_not (s := E) fun z => z ∈ S
  have h6 := h.size E hEB
  rw [h2, h3, smul_eq_mul, smul_eq_mul] at h1
  norm_num at h6
  omega

/-- A triple covering with at most `q ^ 3 + q ^ 2 + q` blocks does not exist. -/
theorem contradiction (h : Cfg q 𝓑) : False := by
  have hq := h.hqz
  have hq0 : (0 : ℤ) < q := by linarith
  obtain ⟨J, hJ, hsum⟩ := h.charging
  have hid := h.sum_G
  have hexc0 : ∀ r ∈ 𝓑.offDiag, 0 ≤ exc q r.1 r.2 := fun r _ => exc_nonneg _ _ _
  -- every pair stays below its budget
  have hloc : ∀ p ∈ pairs X, q * (if f q 𝓑 p.1 p.2 = 0 then ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + q - 2)
      else G 𝓑 p.1 p.2 + J p.1 p.2) ≤ bigU q (f q 𝓑 p.1 p.2) := by
    intro p hp
    have hxy := mem_pairs.1 hp
    split_ifs with h0
    · rw [h0]; unfold bigU; apply le_of_eq; ring
    · have hpos := lt_of_le_of_ne (h.f_nonneg hxy) (Ne.symm h0)
      have h1 : q * (G 𝓑 p.1 p.2 + J p.1 p.2) ≤ q * (G 𝓑 p.1 p.2 + charge q 𝓑 p.1 p.2) :=
        mul_le_mul_of_nonneg_left (by linarith [hJ p.1 p.2]) hq0.le
      rcases h.local_bound hxy hpos with h2 | h2
      · linarith
      · linarith [h2.1]
  have h1 := mul_le_mul_of_nonneg_left hsum hq0.le
  rw [hid, mul_sum (pairs X)] at h1
  have h2 := sum_le_sum hloc
  have h3 := sum_nonneg hexc0
  have h4 : ∑ r ∈ 𝓑.offDiag, exc q r.1 r.2 = 0 := by nlinarith
  have h5 := (sum_eq_zero_iff_of_nonneg hexc0).1 h4
  have h6 := (sum_eq_sum_iff_of_le hloc).1 (le_antisymm h2 (by rw [h4] at h1; linarith))
  -- a positive pair exists
  obtain ⟨p, hp, hpos⟩ : ∃ p ∈ pairs X, 0 < f q 𝓑 p.1 p.2 := by
    by_contra! hcon
    have := sum_nonpos hcon
    rw [h.sum_f_pairs] at this
    have : 0 < ((q : ℤ) ^ 3 + q ^ 2) * q := by positivity
    linarith
  have hxy := mem_pairs.1 hp
  have h7 := h6 p hp
  rw [ite_eq_right hpos.ne'] at h7
  have h8 : q * (G 𝓑 p.1 p.2 + J p.1 p.2) ≤ q * (G 𝓑 p.1 p.2 + charge q 𝓑 p.1 p.2) :=
    mul_le_mul_of_nonneg_left (by linarith [hJ p.1 p.2]) hq0.le
  rcases h.local_bound hxy hpos with h9 | ⟨-, h3', hf3, S, hS, hx, hy⟩
  · linarith
  · exact h.three_false h3' hxy hf3 hS hx hy h5

end Cfg

end TripleCoverings
