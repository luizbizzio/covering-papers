/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 5.5 of the note: the contradiction in the proof of Theorem 1.2.
-/
import TripleCoverings.TwoLocal

namespace TripleCoverings

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The share of a pair after the charging. A tight pair gives away `2` (that is, `d = 1`) for each
core set that contains it, a positive pair receives its charge. -/
noncomputable def share (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : ℚ :=
  if f q 𝓑 x y = 0 then (dd q 𝓑 x y : ℚ) - ∑ S ∈ cores q 𝓑 with x ∈ S ∧ y ∈ S, 2
  else (dd q 𝓑 x y : ℚ) + jj q 𝓑 x y

namespace Cfg2

variable {q : ℕ} {𝓑 : Finset (Finset X)}

/-- The charging moves nothing out of the total. -/
lemma sum_share (h : Cfg2 q 𝓑) :
    ∑ p ∈ pairs X, share q 𝓑 p.1 p.2 = ∑ p ∈ pairs X, (dd q 𝓑 p.1 p.2 : ℚ) := by
  unfold share
  rw [sum_ite, ← sum_filter_add_sum_filter_not (pairs X) fun p => f q 𝓑 p.1 p.2 = 0,
    sum_sub_distrib, sum_add_distrib]
  have h1 : ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0,
      ∑ S ∈ cores q 𝓑 with p.1 ∈ S ∧ p.2 ∈ S, (2 : ℚ) = ∑ S ∈ cores q 𝓑, 2 * (tau q 𝓑 S : ℚ) := by
    rw [sum_comm' (t' := cores q 𝓑)
      (s' := fun S => {p ∈ {p ∈ pairs X | f q 𝓑 p.1 p.2 = 0} | p.1 ∈ S ∧ p.2 ∈ S})]
    · refine sum_congr rfl fun S _ => ?_
      rw [sum_const, Cfg.tau_eq, nsmul_eq_mul]; ring
    · intro p S; simp only [mem_filter]; tauto
  have h2 : ∑ p ∈ pairs X with ¬ f q 𝓑 p.1 p.2 = 0, jj q 𝓑 p.1 p.2
      = ∑ S ∈ cores q 𝓑, 2 * (tau q 𝓑 S : ℚ) := by
    unfold jj
    rw [sum_comm' (t' := cores q 𝓑)
      (s' := fun S => {p ∈ {p ∈ pairs X | ¬ f q 𝓑 p.1 p.2 = 0} | p.1 ∈ S ∧ p.2 ∈ S})]
    · refine sum_congr rfl fun S hS => ?_
      have h3 : (2 : ℚ) ≤ rho q 𝓑 S := by exact_mod_cast h.two_le_rho (mem_cores.1 hS)
      rw [sum_const, rho_eq, nsmul_eq_mul]
      field_simp
    · intro p S; simp only [mem_filter]; tauto
  rw [h1, h2]
  ring

/-- A tight pair keeps nothing if it lies in a core set, and at most `6 - 2 q` otherwise. -/
lemma share_tight (h : Cfg2 q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0) :
    (#(common 𝓑 x y) = q + 1 ∧ share q 𝓑 x y = 0) ∨
      (#(common 𝓑 x y) ≠ q + 1 ∧ share q 𝓑 x y = dd q 𝓑 x y ∧ share q 𝓑 x y ≤ 6 - 2 * q) := by
  by_cases hc : #(common 𝓑 x y) = q + 1
  · left
    refine ⟨hc, ?_⟩
    have hS : IsCore q 𝓑 (common 𝓑 x y) := ⟨x, y, hxy, ht, rfl, hc⟩
    have h1 : {S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} = {common 𝓑 x y} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_cores_filter.2
        ⟨hS, left_mem_common _ _ _, right_mem_common _ _ _⟩, fun S hS' => ?_⟩
      obtain ⟨c, hx, hy⟩ := mem_cores_filter.1 hS'
      exact Cfg.core_eq_common c hx hy ht
    have h2 : dd q 𝓑 x y = 2 := by
      rw [dd, Cfg.Q_eq_through_common]; exact h.DD_core hS
    rw [share, ite_eq_left ht, h1, sum_singleton, h2]
    norm_num
  · right
    have h1 : {S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨c, hx, hy⟩ := mem_cores_filter.1 hS
      have h2 := Cfg.core_eq_common c hx hy ht
      exact hc (h2 ▸ core_card c)
    have h3 : share q 𝓑 x y = dd q 𝓑 x y := by
      rw [share, ite_eq_left ht, h1, sum_empty, sub_zero]
    refine ⟨hc, h3, ?_⟩
    rw [h3]
    exact_mod_cast h.dd_ordinary hxy ht hc

lemma share_le_budget (h : Cfg2 q 𝓑) {x y : X} (hxy : x ≠ y) :
    share q 𝓑 x y ≤ (q + 1) * (q + 2) * f q 𝓑 x y := by
  have hq : (3 : ℚ) ≤ q := by exact_mod_cast h.hq
  by_cases ht : f q 𝓑 x y = 0
  · rw [ht, Int.cast_zero, mul_zero]
    rcases h.share_tight hxy ht with ⟨-, h1⟩ | ⟨-, -, h1⟩
    · exact h1.le
    · linarith
  · have hpos := lt_of_le_of_ne (h.f_nonneg hxy) (Ne.symm ht)
    rw [share, ite_eq_right ht]
    exact (h.local_bound hxy hpos).1

/-- A triple covering with at most `q ^ 3 + q ^ 2 + q` blocks does not exist. -/
theorem contradiction (h : Cfg2 q 𝓑) : False := by
  have hq := h.hqz
  have hexc0 : ∀ r ∈ 𝓑.offDiag, 0 ≤ exc2 q r.1 r.2 := fun r _ => exc2_nonneg _ _ _
  have hloc : ∀ p ∈ pairs X,
      share q 𝓑 p.1 p.2 ≤ (q + 1) * (q + 2) * f q 𝓑 p.1 p.2 := fun p hp =>
    h.share_le_budget (mem_pairs.1 hp)
  have hid : ∑ p ∈ pairs X, (dd q 𝓑 p.1 p.2 : ℚ)
      = ∑ p ∈ pairs X, ((q : ℚ) + 1) * (q + 2) * f q 𝓑 p.1 p.2
        + ((∑ r ∈ 𝓑.offDiag, exc2 q r.1 r.2 : ℤ) : ℚ) := by
    exact_mod_cast h.sum_dd
  have h1 := sum_le_sum hloc
  rw [h.sum_share, hid] at h1
  have h2 := sum_nonneg hexc0
  -- equality everywhere
  have h3 : ∑ r ∈ 𝓑.offDiag, exc2 q r.1 r.2 = 0 := by
    refine le_antisymm ?_ h2
    have : ((∑ r ∈ 𝓑.offDiag, exc2 q r.1 r.2 : ℤ) : ℚ) ≤ 0 := by linarith
    exact_mod_cast this
  have h4 := (sum_eq_zero_iff_of_nonneg hexc0).1 h3
  have h5 := (sum_eq_sum_iff_of_le hloc).1 (by rw [h.sum_share, hid, h3]; simp)
  -- two different blocks have at least `q + 1` common points
  have hD : ∀ B ∈ 𝓑, ∀ C ∈ 𝓑, B ≠ C → 0 ≤ D q B C := by
    intro B hB C hC hBC
    rw [D, ite_eq_right hBC]
    have := exc2_eq_zero (h4 (B, C) (mem_offDiag.2 ⟨hB, hC, hBC⟩))
    simp only at this
    omega
  -- every positive pair has `f = 1`
  have hone : ∀ p ∈ pairs X, f q 𝓑 p.1 p.2 ≠ 0 → f q 𝓑 p.1 p.2 = 1 := by
    intro p hp h0
    have hxy := mem_pairs.1 hp
    have hpos := lt_of_le_of_ne (h.f_nonneg hxy) (Ne.symm h0)
    by_contra hne
    have h6 := (h.local_bound hxy hpos).2 (by omega)
    have h7 := h5 p hp
    rw [share, ite_eq_right h0] at h7
    linarith
  -- every tight pair lies in a core set
  have hcore : ∀ p ∈ pairs X, f q 𝓑 p.1 p.2 = 0 → #(common 𝓑 p.1 p.2) = q + 1 := by
    intro p hp ht
    have hxy := mem_pairs.1 hp
    by_contra hc
    have h7 := h5 p hp
    rw [ht, Int.cast_zero, mul_zero] at h7
    rcases h.share_tight hxy ht with ⟨h8, -⟩ | ⟨-, h8, h9⟩
    · exact hc h8
    · rw [h7] at h8 h9
      have h10 : (2 * q : ℚ) ≤ 6 := by linarith
      have h11 : 2 * q ≤ 6 := by exact_mod_cast h10
      have hq3 := h.hq
      exact h.three_ordinary (by omega) hxy ht hc (by exact_mod_cast h8.symm) hD
  -- count the tight and the positive pairs
  set A := #{p ∈ pairs X | f q 𝓑 p.1 p.2 = 0} with hA
  set F := #{p ∈ pairs X | ¬ f q 𝓑 p.1 p.2 = 0} with hF
  have c1 : (A : ℤ) + F = ((q : ℤ) ^ 3 + q ^ 2 + q) * ((q : ℤ) ^ 3 + q ^ 2 + q - 1) := by
    rw [← h.sum_one_pairs, sum_const, nsmul_eq_mul, mul_one, hA, hF]
    exact_mod_cast card_filter_add_card_filter_not (s := pairs X) fun p => f q 𝓑 p.1 p.2 = 0
  have c2 : (F : ℤ) = ((q : ℤ) ^ 3 + q ^ 2 + q) * (q + 1) := by
    rw [← h.sum_f_pairs, ← sum_filter_add_sum_filter_not (pairs X) fun p => f q 𝓑 p.1 p.2 = 0,
      sum_eq_zero fun p hp => (mem_filter.1 hp).2, zero_add,
      sum_congr rfl fun p hp => hone p (mem_filter.1 hp).1 (mem_filter.1 hp).2, sum_const,
      nsmul_eq_mul, mul_one]
  have c3 : (A : ℤ) ≤ ∑ S ∈ cores q 𝓑, (tau q 𝓑 S : ℤ) := by
    have e1 : {p ∈ pairs X | f q 𝓑 p.1 p.2 = 0} ⊆ (cores q 𝓑).biUnion fun S =>
        {p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 = 0} := by
      intro p hp
      obtain ⟨hp, ht⟩ := mem_filter.1 hp
      exact mem_biUnion.2 ⟨common 𝓑 p.1 p.2, mem_cores.2
        ⟨_, _, mem_pairs.1 hp, ht, rfl, hcore p hp ht⟩, mem_filter.2
        ⟨hp, ⟨left_mem_common _ _ _, right_mem_common _ _ _⟩, ht⟩⟩
    have e2 := (card_le_card e1).trans card_biUnion_le
    exact_mod_cast e2
  have c4 : ∑ S ∈ cores q 𝓑, (rho q 𝓑 S : ℤ) ≤ F := by
    have e1 : ∑ S ∈ cores q 𝓑, (rho q 𝓑 S : ℤ)
        = ∑ p ∈ pairs X with ¬ f q 𝓑 p.1 p.2 = 0,
          ∑ _S ∈ cores q 𝓑 with p.1 ∈ _S ∧ p.2 ∈ _S, (1 : ℤ) := by
      symm
      rw [sum_comm' (t' := cores q 𝓑)
        (s' := fun S => {p ∈ {p ∈ pairs X | ¬ f q 𝓑 p.1 p.2 = 0} | p.1 ∈ S ∧ p.2 ∈ S})]
      · refine sum_congr rfl fun S _ => ?_
        rw [sum_const, rho_eq, nsmul_eq_mul, mul_one]
      · intro p S; simp only [mem_filter]; tauto
    rw [e1, hF, ← mul_one (#{p ∈ pairs X | ¬ f q 𝓑 p.1 p.2 = 0} : ℤ), ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨hp, h0⟩ := mem_filter.1 hp
    rw [sum_const, nsmul_eq_mul, mul_one]
    have : #{S ∈ cores q 𝓑 | p.1 ∈ S ∧ p.2 ∈ S} ≤ 1 := by
      rw [card_le_one]
      intro S hS S' hS'
      obtain ⟨c, hx, hy⟩ := mem_cores_filter.1 hS
      obtain ⟨c', hx', hy'⟩ := mem_cores_filter.1 hS'
      exact h.core_unique c c' hx hy hx' hy' (by rw [hone p hp h0]; linarith)
    exact_mod_cast this
  have c5 : 2 * ∑ S ∈ cores q 𝓑, (tau q 𝓑 S : ℤ)
      ≤ (q * (q + 1) - 2) * ∑ S ∈ cores q 𝓑, (rho q 𝓑 S : ℤ) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun S hS => ?_
    have e1 := h.two_le_rho (mem_cores.1 hS)
    have e2 := tau_add_rho (mem_cores.1 hS)
    nlinarith
  have c6 := mul_le_mul_of_nonneg_left c4 (show (0 : ℤ) ≤ q * (q + 1) - 2 by nlinarith)
  have c7 : 2 * (A : ℤ) ≤ (q * (q + 1) - 2) * F := by linarith
  have c8 : (A : ℤ) = ((q : ℤ) ^ 3 + q ^ 2 + q) * ((q : ℤ) ^ 3 + q ^ 2 + q - 1)
      - ((q : ℤ) ^ 3 + q ^ 2 + q) * (q + 1) := by linarith
  rw [c8, c2] at c7
  have hv : (0 : ℤ) < (q : ℤ) ^ 3 + q ^ 2 + q := by positivity
  have c9 : ((q : ℤ) ^ 3 + q ^ 2 + q) * (q ^ 3 + q - 2) ≤ ((q : ℤ) ^ 3 + q ^ 2 + q) * 0 := by
    linarith
  have c10 := le_of_mul_le_mul_left c9 hv
  have c11 : (0 : ℤ) < (q : ℤ) ^ 3 := by positivity
  linarith

end Cfg2

end TripleCoverings
