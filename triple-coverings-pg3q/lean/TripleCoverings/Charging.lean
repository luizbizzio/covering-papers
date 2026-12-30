/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Tight pairs without a core (Lemma 4.1 of the note) and the charging of the cores (Section 4.3).
-/
import TripleCoverings.Tight

namespace TripleCoverings

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

open Classical in
/-- All core sets. -/
noncomputable def cores (q : ℕ) (𝓑 : Finset (Finset X)) : Finset (Finset X) :=
  {S | IsCore q 𝓑 S}

/-- The number of ordered tight pairs in `S`, that is, `2 t_Q` in the note. -/
def tau (q : ℕ) (𝓑 : Finset (Finset X)) (S : Finset X) : ℕ :=
  #{p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 = 0}

/-- The largest possible value of twice the charge `J_p`: all cores whose core set contains the
pair charge it. -/
noncomputable def charge (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : ℤ :=
  ∑ S ∈ cores q 𝓑 with x ∈ S ∧ y ∈ S, ((q : ℤ) - 1) * tau q 𝓑 S

lemma mem_cores {q : ℕ} {𝓑 : Finset (Finset X)} {S : Finset X} :
    S ∈ cores q 𝓑 ↔ IsCore q 𝓑 S := by simp [cores]

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

/-- Step 6, Lemma 4.1 of the note: `2 H_p ≤ 2 B = (q - 1) (k - 2)` for a tight pair without core.

The proof differs from the note. Let `n ≤ q - 2` entries equal `q`. The other entries lie in
`[0, q - 1]` and sum to `q (q - 1 - n)`. For `n ≥ 1` this is not a multiple of `q - 1`, so one
entry lies strictly between `0` and `q - 1`. -/
theorem G_tight_le (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0)
    (hc : #(common 𝓑 x y) ≠ q + 1) : G 𝓑 x y ≤ ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + q - 2) := by
  have hq := h.hqz
  have h1 := h.tight_split hxy ht
  have h2 := h.card_common_le hxy ht
  rw [card_common q 𝓑 hxy, ht, add_zero] at hc h2
  set R := {z ∈ others x y | ¬ g 𝓑 x y z = q} with hR
  set n := #{z ∈ others x y | g 𝓑 x y z = q} with hn
  have hnq : (n : ℤ) ≤ q - 2 := by omega
  -- bounds for the entries different from `q`
  have hb : ∀ z ∈ R, 0 ≤ g 𝓑 x y z ∧ g 𝓑 x y z ≤ q - 1 := fun z hz => by
    have hz' := mem_filter.1 hz
    have h3 := g_le q 𝓑 x y z
    rw [ht, add_zero] at h3
    exact ⟨h.g_nonneg hxy hz'.1, Int.le_sub_one_of_lt (lt_of_le_of_ne h3 hz'.2)⟩
  have hnn : ∀ z ∈ R, 0 ≤ g 𝓑 x y z * (q - 1 - g 𝓑 x y z) := fun z hz =>
    mul_nonneg (hb z hz).1 (by linarith [(hb z hz).2])
  -- the value of `G`
  have hG : G 𝓑 x y = n * ((q : ℤ) * (q + 1)) + q * (q * (q - 1) - n * q)
      - ∑ z ∈ R, g 𝓑 x y z * (q - 1 - g 𝓑 x y z) := by
    have e1 : ∑ z ∈ others x y with g 𝓑 x y z = q, g 𝓑 x y z * (g 𝓑 x y z + 1)
        = #{z ∈ others x y | g 𝓑 x y z = q} • ((q : ℤ) * (q + 1)) :=
      sum_eq_card_nsmul fun z hz => by rw [(mem_filter.1 hz).2]
    have e2 : ∑ z ∈ R, g 𝓑 x y z * (g 𝓑 x y z + 1) = q * ∑ z ∈ R, g 𝓑 x y z
        - ∑ z ∈ R, g 𝓑 x y z * (q - 1 - g 𝓑 x y z) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by ring
    rw [G, ← sum_filter_add_sum_filter_not _ fun z => g 𝓑 x y z = q, e1, ← hR, e2, ← hn,
      nsmul_eq_mul, ← h1]
    ring
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have := sum_nonneg hnn
    rw [hG, h0]
    push_cast
    nlinarith
  · have hpos' : (1 : ℤ) ≤ n := by exact_mod_cast hpos
    obtain ⟨z, hz, hz0, hz1⟩ : ∃ z ∈ R, g 𝓑 x y z ≠ 0 ∧ g 𝓑 x y z ≠ q - 1 := by
      by_contra! hcon
      have hdvd : ((q : ℤ) - 1) ∣ ∑ z ∈ R, g 𝓑 x y z := dvd_sum fun z hz => by
        by_cases e : g 𝓑 x y z = 0
        · rw [e]; exact dvd_zero _
        · rw [hcon z hz e]
      have e : ∑ z ∈ R, g 𝓑 x y z = ((q : ℤ) - 1) * (q - 1 - n) + (q - 1 - n) := by
        linear_combination h1
      rw [e, dvd_add_right (dvd_mul_right _ _)] at hdvd
      have := Int.le_of_dvd (by linarith) hdvd
      linarith
    have h3 := single_le_sum hnn hz
    have h4 := hb z hz
    have h5 : 1 ≤ g 𝓑 x y z := by omega
    have h6 : g 𝓑 x y z ≤ q - 2 := by omega
    have h7 : (q : ℤ) - 2 ≤ g 𝓑 x y z * (q - 1 - g 𝓑 x y z) := by nlinarith
    rw [hG]
    nlinarith

lemma tau_eq (S : Finset X) (q : ℕ) (𝓑 : Finset (Finset X)) :
    ({p ∈ {p ∈ pairs X | f q 𝓑 p.1 p.2 = 0} | p.1 ∈ S ∧ p.2 ∈ S} : Finset (X × X)).card
      = tau q 𝓑 S := by
  rw [tau, filter_filter]
  congr 1
  ext p; simp only [mem_filter]; tauto

/-- Step 8, inequality (3) of the note, with a charge `J` that is at most `charge`. As in the note,
every core chooses one positive pair in its core set and charges it. -/
theorem charging (h : Cfg q 𝓑) :
    ∃ J : X → X → ℤ, (∀ x y, J x y ≤ charge q 𝓑 x y) ∧
      ∑ p ∈ pairs X, G 𝓑 p.1 p.2 ≤ ∑ p ∈ pairs X,
        if f q 𝓑 p.1 p.2 = 0 then ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + q - 2)
        else G 𝓑 p.1 p.2 + J p.1 p.2 := by
  classical
  have hq := h.hqz
  have hq3 := h.hq
  have : Nonempty X := Fintype.card_pos_iff.1 (by rw [h.hX]; positivity)
  -- the chosen positive pair of each core
  have hex : ∀ S, IsCore q 𝓑 S →
      ∃ p : X × X, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ 0 < f q 𝓑 p.1 p.2 := fun S hS => by
    obtain ⟨a, ha, b, hb, hab, hf⟩ := h.core_pos hS
    exact ⟨(a, b), ha, hb, hab, hf⟩
  choose! P hP using hex
  have hw : ∀ S, 0 ≤ ((q : ℤ) - 1) * tau q 𝓑 S := fun S => mul_nonneg (by linarith) (by positivity)
  refine ⟨fun x y => ∑ S ∈ cores q 𝓑 with (x, y) = P S ∨ (x, y) = (P S).swap,
    ((q : ℤ) - 1) * tau q 𝓑 S, fun x y => ?_, ?_⟩
  · refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S _ _ => hw S
    obtain ⟨hS, e⟩ := mem_filter.1 hS
    obtain ⟨h1, h2, -, -⟩ := hP S (mem_cores.1 hS)
    refine mem_filter.2 ⟨hS, ?_⟩
    rcases e with e | e
    · rw [← e] at h1 h2; exact ⟨h1, h2⟩
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [Prod.fst_swap, Prod.snd_swap] at e1 e2
      rw [e1, e2]; exact ⟨h2, h1⟩
  rw [sum_ite, ← sum_filter_add_sum_filter_not (pairs X) fun p => f q 𝓑 p.1 p.2 = 0,
    sum_add_distrib]
  -- the total charge
  have hJ : ∑ p ∈ pairs X with ¬ f q 𝓑 p.1 p.2 = 0,
      ∑ S ∈ cores q 𝓑 with (p.1, p.2) = P S ∨ (p.1, p.2) = (P S).swap,
        ((q : ℤ) - 1) * tau q 𝓑 S
      = ∑ S ∈ cores q 𝓑, 2 * (((q : ℤ) - 1) * tau q 𝓑 S) := by
    rw [sum_comm' (t' := cores q 𝓑) (s' := fun S => {P S, (P S).swap})]
    · refine sum_congr rfl fun S hS => ?_
      obtain ⟨-, -, h3, -⟩ := hP S (mem_cores.1 hS)
      rw [sum_const, card_pair, nsmul_eq_mul]
      · rfl
      · intro e
        exact h3 (congrArg Prod.fst e)
    · intro p S
      simp only [mem_filter, mem_insert, mem_singleton, mem_pairs, Prod.mk.eta]
      constructor
      · rintro ⟨-, hS, e⟩; exact ⟨e, hS⟩
      · rintro ⟨e, hS⟩
        obtain ⟨-, -, h3, h4⟩ := hP S (mem_cores.1 hS)
        refine ⟨?_, hS, e⟩
        rcases e with rfl | rfl
        · exact ⟨h3, h4.ne'⟩
        · exact ⟨h3.symm, by rw [Prod.fst_swap, Prod.snd_swap, f_comm]; exact h4.ne'⟩
  -- the tight pairs
  have hT : ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0, G 𝓑 p.1 p.2
      ≤ ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0, (((q : ℤ) - 1) * ((q : ℤ) ^ 2 + q - 2)
        + ∑ S ∈ cores q 𝓑 with p.1 ∈ S ∧ p.2 ∈ S, 2 * ((q : ℤ) - 1)) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp, ht⟩ := mem_filter.1 hp
    have hxy := mem_pairs.1 hp
    have hnn : ∀ S ∈ {S ∈ cores q 𝓑 | p.1 ∈ S ∧ p.2 ∈ S}, 0 ≤ 2 * ((q : ℤ) - 1) :=
      fun _ _ => by linarith
    by_cases hc : #(common 𝓑 p.1 p.2) = q + 1
    · have hS : common 𝓑 p.1 p.2 ∈ {S ∈ cores q 𝓑 | p.1 ∈ S ∧ p.2 ∈ S} :=
        mem_filter.2 ⟨mem_cores.2 ⟨_, _, hxy, ht, rfl, hc⟩, left_mem_common _ _ _,
          right_mem_common _ _ _⟩
      have := single_le_sum hnn hS
      rw [h.G_core hxy ht hc]
      linarith
    · have := sum_nonneg hnn
      linarith [h.G_tight_le hxy ht hc]
  have hT2 : ∑ p ∈ pairs X with f q 𝓑 p.1 p.2 = 0,
      ∑ S ∈ cores q 𝓑 with p.1 ∈ S ∧ p.2 ∈ S, 2 * ((q : ℤ) - 1)
      = ∑ S ∈ cores q 𝓑, 2 * (((q : ℤ) - 1) * tau q 𝓑 S) := by
    rw [sum_comm' (t' := cores q 𝓑)
      (s' := fun S => {p ∈ {p ∈ pairs X | f q 𝓑 p.1 p.2 = 0} | p.1 ∈ S ∧ p.2 ∈ S})]
    · refine sum_congr rfl fun S _ => ?_
      rw [sum_const, tau_eq, nsmul_eq_mul]; ring
    · intro p S; simp only [mem_filter]; tauto
  rw [sum_add_distrib, hT2] at hT
  rw [hJ]
  linarith

/-- If all pairs inside `T ⊆ S` are positive, they are not among the tight pairs of `S`. -/
lemma tau_add_le {S T : Finset X} (hS : IsCore q 𝓑 S) (hTS : T ⊆ S)
    (hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → f q 𝓑 a b ≠ 0) :
    (tau q 𝓑 S : ℤ) + #T * (#T - 1) ≤ q * (q + 1) := by
  have hc : #S = q + 1 := by obtain ⟨_, _, _, _, _, hc⟩ := hS; exact hc
  have hd : Disjoint {p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 = 0} T.offDiag := by
    rw [disjoint_left]
    intro p hp hp'
    have h1 := mem_offDiag.1 hp'
    exact hT _ h1.1 _ h1.2.1 h1.2.2 (mem_filter.1 hp).2.2
  have hsub : {p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 = 0} ∪ T.offDiag ⊆ S.offDiag := by
    refine union_subset (fun p hp => ?_) (offDiag_mono hTS)
    have h1 := mem_filter.1 hp
    exact mem_offDiag.2 ⟨h1.2.1.1, h1.2.1.2, mem_pairs.1 h1.1⟩
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hd, offDiag_card, offDiag_card, hc] at h1
  have h2 : ((#T * #T - #T : ℕ) : ℤ) = #T * (#T - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  have h3 : (((q + 1) * (q + 1) - (q + 1) : ℕ) : ℤ) = q * (q + 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  rw [← h2, ← h3]
  exact_mod_cast h1

/-- `2 t_Q ≤ (q + 1) q - 2`, because a core set contains a positive pair. -/
lemma tau_le (h : Cfg q 𝓑) {S : Finset X} (hS : IsCore q 𝓑 S) :
    (tau q 𝓑 S : ℤ) ≤ (q : ℤ) ^ 2 + q - 2 := by
  obtain ⟨a, ha, b, hb, hab, hf⟩ := h.core_pos hS
  have h1 := tau_add_le (T := {a, b}) hS (by simp [insert_subset_iff, ha, hb]) (by
    intro c hc d hd hcd
    simp only [mem_insert, mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact absurd rfl hcd
    · exact hf.ne'
    · rw [f_comm]; exact hf.ne'
    · exact absurd rfl hcd)
  rw [card_pair hab] at h1
  push_cast at h1
  linarith

end Cfg

end TripleCoverings
