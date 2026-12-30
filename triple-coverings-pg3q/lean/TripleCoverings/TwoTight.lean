/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 5.3 of the note: tight pairs and cores for the second parameter pair. `IsCore`, `common`
and `through` are the same notions as in `Tight.lean`.
-/
import TripleCoverings.TwoCount

namespace TripleCoverings

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

namespace Cfg2

variable {q : ℕ} {𝓑 : Finset (Finset X)}

lemma core_card {S : Finset X} (hS : IsCore q 𝓑 S) : #S = q + 1 := by
  obtain ⟨_, _, _, _, _, hc⟩ := hS; exact hc

/-- For a tight pair, the entries equal to `q` and the rest of the sum. -/
lemma tight_split (h : Cfg2 q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0) :
    (#{z ∈ others x y | g 𝓑 x y z = q} : ℤ) * q
      + ∑ z ∈ others x y with ¬ g 𝓑 x y z = q, g 𝓑 x y z = q * (q - 1) + 1 := by
  have h1 := h.sum_g hxy
  rw [ht, mul_zero, add_zero, ← sum_filter_add_sum_filter_not _ fun z => g 𝓑 x y z = q] at h1
  rw [← h1, add_left_inj, ← nsmul_eq_mul]
  exact (sum_eq_card_nsmul fun z hz => (mem_filter.1 hz).2).symm

/-- The common set of a tight pair has at most `q + 1` points. -/
lemma card_common_le (h : Cfg2 q 𝓑) {x y : X} (hxy : x ≠ y) (ht : f q 𝓑 x y = 0) :
    #(common 𝓑 x y) ≤ q + 1 := by
  have h1 := h.tight_split hxy ht
  have h2 : 0 ≤ ∑ z ∈ others x y with ¬ g 𝓑 x y z = q, g 𝓑 x y z :=
    sum_nonneg fun z hz => h.g_nonneg hxy (mem_filter.1 hz).1
  have hq := h.hqz
  rw [card_common q 𝓑 hxy, ht, add_zero]
  have h3 : (#{z ∈ others x y | g 𝓑 x y z = q} : ℤ) < q := by
    refine lt_of_mul_lt_mul_right ?_ (show (0 : ℤ) ≤ q by linarith)
    linarith
  omega

/-- Outside its common set, a core has one exceptional point `e`, which lies in two of its blocks.
Every other point outside the common set lies in exactly one block of the core. -/
lemma core_exc (h : Cfg2 q 𝓑) {S : Finset X} (hS : IsCore q 𝓑 S) :
    ∃ e, e ∉ S ∧ cnt (through 𝓑 S) e = 2 ∧ ∀ z, z ∉ S → z ≠ e → cnt (through 𝓑 S) z = 1 := by
  obtain ⟨x, y, hxy, ht, rfl, hc⟩ := hS
  rw [← Cfg.Q_eq_through_common]
  have h1 := h.tight_split hxy ht
  rw [card_common q 𝓑 hxy, ht, add_zero] at hc
  have h3 : (#{z ∈ others x y | g 𝓑 x y z = q} : ℤ) = q - 1 := by omega
  rw [h3] at h1
  set R := {z ∈ others x y | ¬ g 𝓑 x y z = q} with hR
  have h4 : ∑ z ∈ R, g 𝓑 x y z = 1 := by linarith
  have hnn : ∀ z ∈ R, 0 ≤ g 𝓑 x y z := fun z hz => h.g_nonneg hxy (mem_filter.1 hz).1
  have hRm : ∀ z, z ∈ R ↔ z ∉ common 𝓑 x y := by
    intro z
    rw [hR, mem_filter, mem_common_iff q, ht, add_zero, mem_others]
    refine ⟨fun hz => hz.2, fun hz => ⟨⟨?_, ?_⟩, hz⟩⟩
    · rintro rfl
      exact hz (by have := (mem_common_iff q).1 (right_mem_common 𝓑 x z); rwa [ht, add_zero] at this)
    · rintro rfl
      exact hz (by have := (mem_common_iff q).1 (left_mem_common 𝓑 z y); rwa [ht, add_zero] at this)
  obtain ⟨e, he, he0⟩ : ∃ e ∈ R, g 𝓑 x y e ≠ 0 := by
    by_contra! hcon
    rw [sum_eq_zero hcon] at h4
    exact zero_ne_one h4
  rw [← add_sum_erase _ _ he] at h4
  have h5 : 0 ≤ ∑ z ∈ R.erase e, g 𝓑 x y z := sum_nonneg fun z hz => hnn z (mem_of_mem_erase hz)
  have h6 := hnn e he
  have h7 : ∑ z ∈ R.erase e, g 𝓑 x y z = 0 := by omega
  have h8 := (sum_eq_zero_iff_of_nonneg fun z hz => hnn z (mem_of_mem_erase hz)).1 h7
  refine ⟨e, (hRm e).1 he, ?_, fun z hz hze => ?_⟩
  · have : g 𝓑 x y e = 1 := by omega
    unfold g at this; omega
  · have := h8 z (mem_erase.2 ⟨hze, (hRm z).2 hz⟩)
    unfold g at this; omega

/-- Every point lies in a block of a core. -/
lemma core_cover (h : Cfg2 q 𝓑) {S : Finset X} (hS : IsCore q 𝓑 S) (z : X) :
    0 < cnt (through 𝓑 S) z := by
  by_cases hz : z ∈ S
  · rw [cnt, filter_true_of_mem fun B hB => (mem_through.1 hB).2 hz, Cfg.core_card_through hS]
    omega
  · obtain ⟨e, -, h1, h2⟩ := h.core_exc hS
    by_cases hze : z = e
    · rw [hze, h1]; omega
    · rw [h2 z hz hze]; omega

/-- `d_p = 1` for a core pair: in the core, one intersection has `q + 2` points and the others
have `q + 1`. -/
lemma DD_core (h : Cfg2 q 𝓑) {S : Finset X} (hS : IsCore q 𝓑 S) : DD q (through 𝓑 S) = 2 := by
  have hT := Cfg.core_card_through hS
  have hc := core_card hS
  obtain ⟨e, he, h1, h2⟩ := h.core_exc hS
  have h3 : ∀ z, (cnt (through 𝓑 S) z : ℤ) ^ 2
      = 1 + (if z ∈ S then ((q : ℤ) + 1) ^ 2 - 1 else 0) + if z = e then 3 else 0 := by
    intro z
    by_cases hz : z ∈ S
    · have hze : z ≠ e := fun h => he (h ▸ hz)
      rw [cnt, filter_true_of_mem fun B hB => (mem_through.1 hB).2 hz, hT]
      simp only [hz, hze, ite_true, ite_false]; push_cast; ring
    · by_cases hze : z = e
      · subst hze; rw [h1]; simp [hz]
      · rw [h2 z hz hze]; simp [hz, hze]
  rw [h.DD_eq (show through 𝓑 S ⊆ 𝓑 from filter_subset _ _), hT, sum_congr rfl fun z _ => h3 z, sum_add_distrib,
    sum_add_distrib, sum_ite_mem, univ_inter, sum_ite_eq', ite_eq_left (mem_univ e), sum_const,
    sum_const, hc, card_univ, nsmul_eq_mul, nsmul_eq_mul, h.cardX]
  push_cast; ring

/-- Lemma 5.2 (b): a core set contains a positive pair. -/
lemma core_pos (h : Cfg2 q 𝓑) {S : Finset X} (hS : IsCore q 𝓑 S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ 0 < f q 𝓑 a b := by
  by_contra! hcon
  have hcS := core_card hS
  have hT := Cfg.core_card_through hS
  have h1 : ∀ B ∈ 𝓑 \ through 𝓑 S, #(S ∩ B) ≤ 1 := by
    intro B hB
    rw [mem_sdiff] at hB
    rw [card_le_one]
    intro a ha b hb
    rw [mem_inter] at ha hb
    by_contra hab
    have ht := le_antisymm (hcon a ha.1 b hb.1 hab) (h.f_nonneg hab)
    exact hB.2 (Cfg.core_Q_eq hS ha.1 hb.1 ht ▸ mem_Q.2 ⟨hB.1, ha.2, hb.2⟩)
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

/-- Two blocks of a core that share a point `z` outside the common set are the two blocks through
the exceptional point, and `z` is that point. -/
lemma core_two (h : Cfg2 q 𝓑) {S : Finset X} (hS : IsCore q 𝓑 S) {A B : Finset X}
    (hA : A ∈ through 𝓑 S) (hB : B ∈ through 𝓑 S) (hAB : A ≠ B) {z : X} (hz : z ∉ S)
    (hzA : z ∈ A) (hzB : z ∈ B) :
    (∀ w ∉ S, w ∈ A → w ∈ B → w = z) ∧ ∀ C ∈ through 𝓑 S, z ∈ C → C = A ∨ C = B := by
  obtain ⟨e, -, h1, h2⟩ := h.core_exc hS
  have hsub : ∀ w, w ∈ A → w ∈ B → ({A, B} : Finset (Finset X)) ⊆ {C ∈ through 𝓑 S | w ∈ C} := by
    intro w hwA hwB C hC
    rcases mem_insert.1 hC with rfl | hC
    · exact mem_filter.2 ⟨hA, hwA⟩
    · rw [mem_singleton.1 hC]; exact mem_filter.2 ⟨hB, hwB⟩
  have key : ∀ w ∉ S, w ∈ A → w ∈ B → w = e := by
    intro w hw hwA hwB
    by_contra hwe
    have h3 := card_le_card (hsub w hwA hwB)
    rw [card_pair hAB] at h3
    have h4 := h2 w hw hwe
    rw [cnt] at h4
    omega
  have hze := key z hz hzA hzB
  refine ⟨fun w hw hwA hwB => (key w hw hwA hwB).trans hze.symm, fun C hC hzC => ?_⟩
  have h5 : ({A, B} : Finset (Finset X)) = {C ∈ through 𝓑 S | z ∈ C} := by
    refine eq_of_subset_of_card_le (hsub z hzA hzB) ?_
    rw [card_pair hAB]
    rw [← hze] at h1
    exact le_of_eq h1
  have h6 : C ∈ ({A, B} : Finset (Finset X)) := by rw [h5]; exact mem_filter.2 ⟨hC, hzC⟩
  simpa using h6

/-- Lemma 5.2 (c): two different cores share at most one block. -/
lemma core_inter (h : Cfg2 q 𝓑) {S S' : Finset X} (hS : IsCore q 𝓑 S) (hS' : IsCore q 𝓑 S')
    (hne : S ≠ S') : #(through 𝓑 S ∩ through 𝓑 S') ≤ 1 := by
  by_contra! hcon
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 hcon
  rw [mem_inter] at hA hB
  have hc := core_card hS
  have hc' := core_card hS'
  have hT := Cfg.core_card_through hS
  have hT' := Cfg.core_card_through hS'
  have hq := h.hqz
  obtain ⟨e, he', he⟩ : ∃ z ∈ S', z ∉ S := by
    by_contra! hcon
    exact hne (eq_of_subset_of_card_le hcon (by rw [hc, hc'])).symm
  have heA := (mem_through.1 hA.2).2 he'
  have heB := (mem_through.1 hB.2).2 he'
  obtain ⟨k1, k2⟩ := h.core_two hS hA.1 hB.1 hAB he heA heB
  -- `S' \ S = {e}`, so the two sets share `q` points
  have hSS : #(S ∩ S') = q := by
    have e1 : S' \ S = {e} := by
      ext z
      rw [mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨hz', hz⟩
        exact k1 z hz ((mem_through.1 hA.2).2 hz') ((mem_through.1 hB.2).2 hz')
      · rintro rfl; exact ⟨he', he⟩
    have e2 := card_sdiff_add_card_inter S' S
    rw [e1, card_singleton, hc', inter_comm] at e2
    omega
  -- `A ∩ B = S ∪ {e}`
  have hABc : #(A ∩ B) = q + 2 := by
    have e1 : A ∩ B = insert e S := by
      ext z
      rw [mem_inter, mem_insert]
      constructor
      · rintro ⟨hzA, hzB⟩
        by_cases hz : z ∈ S
        · exact Or.inr hz
        · exact Or.inl (k1 z hz hzA hzB)
      · rintro (rfl | hz)
        · exact ⟨heA, heB⟩
        · exact ⟨(mem_through.1 hA.1).2 hz, (mem_through.1 hB.1).2 hz⟩
    rw [e1, card_insert_of_notMem he, hc]
  -- the cores share no third block
  have hTT : through 𝓑 S ∩ through 𝓑 S' = {A, B} := by
    ext C
    rw [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hC, hC'⟩
      exact k2 C hC ((mem_through.1 hC').2 he')
    · rintro (rfl | rfl)
      · exact hA
      · exact hB
  set U := through 𝓑 S \ through 𝓑 S' with hU
  set V := through 𝓑 S' \ through 𝓑 S with hV
  have hUc : (#U : ℤ) = q - 1 := by
    have e1 := card_sdiff_add_card_inter (through 𝓑 S) (through 𝓑 S')
    rw [hTT, card_pair hAB, hT, ← hU] at e1
    omega
  have hVc : (#V : ℤ) = q - 1 := by
    have e1 := card_sdiff_add_card_inter (through 𝓑 S') (through 𝓑 S)
    rw [inter_comm, hTT, card_pair hAB, hT', ← hV] at e1
    omega
  have hd : Disjoint U V := by
    rw [disjoint_left]
    intro C hC hC'
    exact (mem_sdiff.1 hC').2 (mem_sdiff.1 hC).1
  -- upper bound from the form
  have hup := h.cross_le (sdiff_subset.trans (filter_subset _ _) : U ⊆ 𝓑)
    (sdiff_subset.trans (filter_subset _ _) : V ⊆ 𝓑) hd
  have e1 : ∑ r ∈ U ×ˢ V, D q r.1 r.2
      = ∑ x, (cnt U x : ℤ) * cnt V x - (q + 1) * ((#U : ℤ) * #V) := by
    rw [sum_cnt_mul]
    have e2 : ∀ r ∈ U ×ˢ V, D q r.1 r.2 = (#(r.1 ∩ r.2) : ℤ) - (q + 1) := by
      intro r hr
      rw [mem_product] at hr
      rw [D, ite_eq_right]
      intro h0
      exact disjoint_left.1 hd hr.1 (h0 ▸ hr.2)
    rw [sum_congr rfl e2, sum_sub_distrib, sum_const, card_product, nsmul_eq_mul]
    push_cast; ring
  -- lower bound from the points
  have hlow : ((q : ℤ) - 1) ^ 2 * #(S ∩ S') + #(univ \ (A ∪ B))
      ≤ ∑ x, (cnt U x : ℤ) * cnt V x := by
    have e3 : ((q : ℤ) - 1) ^ 2 * #(S ∩ S') + #(univ \ (A ∪ B))
        = ∑ x, ((if x ∈ S ∩ S' then ((q : ℤ) - 1) ^ 2 else 0)
          + if x ∈ univ \ (A ∪ B) then 1 else 0) := by
      rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [e3]
    refine sum_le_sum fun z _ => ?_
    by_cases hz : z ∈ S ∩ S'
    · have hzz := mem_inter.1 hz
      have h1 : z ∉ univ \ (A ∪ B) := by
        rw [mem_sdiff]
        exact fun h0 => h0.2 (mem_union_left _ ((mem_through.1 hA.1).2 hzz.1))
      have h2 : cnt U z = #U := by
        rw [cnt, filter_true_of_mem fun C hC => (mem_through.1 (mem_sdiff.1 hC).1).2 hzz.1]
      have h3 : cnt V z = #V := by
        rw [cnt, filter_true_of_mem fun C hC => (mem_through.1 (mem_sdiff.1 hC).1).2 hzz.2]
      rw [ite_eq_left hz, ite_eq_right h1, h2, h3, hUc, hVc]
      exact le_of_eq (by ring)
    · rw [ite_eq_right hz, zero_add]
      split_ifs with h1
      · have h2 := (mem_sdiff.1 h1).2
        rw [mem_union, not_or] at h2
        -- a block of either core through `z` is neither `A` nor `B`
        have h3 : 0 < cnt U z := by
          obtain ⟨C, hC⟩ := card_pos.1 (h.core_cover hS z)
          obtain ⟨hC, hzC⟩ := mem_filter.1 hC
          refine card_pos.2 ⟨C, mem_filter.2 ⟨mem_sdiff.2 ⟨hC, fun hC' => ?_⟩, hzC⟩⟩
          have : C ∈ ({A, B} : Finset (Finset X)) := hTT ▸ mem_inter.2 ⟨hC, hC'⟩
          rcases mem_insert.1 this with rfl | h4
          · exact h2.1 hzC
          · exact h2.2 (mem_singleton.1 h4 ▸ hzC)
        have h4 : 0 < cnt V z := by
          obtain ⟨C, hC⟩ := card_pos.1 (h.core_cover hS' z)
          obtain ⟨hC, hzC⟩ := mem_filter.1 hC
          refine card_pos.2 ⟨C, mem_filter.2 ⟨mem_sdiff.2 ⟨hC, fun hC' => ?_⟩, hzC⟩⟩
          have : C ∈ ({A, B} : Finset (Finset X)) := hTT ▸ mem_inter.2 ⟨hC', hC⟩
          rcases mem_insert.1 this with rfl | h4
          · exact h2.1 hzC
          · exact h2.2 (mem_singleton.1 h4 ▸ hzC)
        exact_mod_cast Nat.mul_pos h3 h4
      · positivity
  have hout : (#(univ \ (A ∪ B)) : ℤ) = (q : ℤ) ^ 3 - q ^ 2 := by
    have e4 := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
    have e5 := card_union_add_card_inter A B
    have e6 := h.sizez (mem_through.1 hA.1).1
    have e7 := h.sizez (mem_through.1 hB.1).1
    have e8 := h.cardX
    rw [card_univ] at e4
    rw [hABc] at e5
    have e9 : (#(univ \ (A ∪ B)) : ℤ) + #(A ∪ B) = (Fintype.card X : ℕ) := by exact_mod_cast e4
    have e10 : (#(A ∪ B) : ℤ) + (q + 2) = #A + #B := by exact_mod_cast e5
    linarith
  rw [hout, hSS] at hlow
  rw [e1, hUc, hVc] at hup
  nlinarith

/-- Lemma 5.2 (d), first part, slightly stronger: if `f_p < q`, at most one core set contains
`p`. -/
lemma core_unique (h : Cfg2 q 𝓑) {S S' : Finset X} (hS : IsCore q 𝓑 S) (hS' : IsCore q 𝓑 S')
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hx' : x ∈ S') (hy' : y ∈ S')
    (hf : f q 𝓑 x y < q) : S = S' := by
  by_contra hne
  have h1 := h.core_inter hS hS' hne
  have h2 := card_union_add_card_inter (through 𝓑 S) (through 𝓑 S')
  have h3 := card_le_card (union_subset (Cfg.through_subset_Q (𝓑 := 𝓑) hx hy)
    (Cfg.through_subset_Q (𝓑 := 𝓑) hx' hy'))
  rw [Cfg.core_card_through hS, Cfg.core_card_through hS'] at h2
  unfold f at hf
  omega

/-- Lemma 5.2 (d), second part: at most two core sets contain a given pair. -/
lemma core_not_three (h : Cfg2 q 𝓑) {S₁ S₂ S₃ : Finset X} (h₁ : IsCore q 𝓑 S₁)
    (h₂ : IsCore q 𝓑 S₂) (h₃ : IsCore q 𝓑 S₃) (h12 : S₁ ≠ S₂) (h13 : S₁ ≠ S₃) (h23 : S₂ ≠ S₃)
    {x y : X} (hxy : x ≠ y) (x₁ : x ∈ S₁) (y₁ : y ∈ S₁) (x₂ : x ∈ S₂) (y₂ : y ∈ S₂)
    (x₃ : x ∈ S₃) (y₃ : y ∈ S₃) : False := by
  have i12 := h.core_inter h₁ h₂ h12
  have i13 := h.core_inter h₁ h₃ h13
  have i23 := h.core_inter h₂ h₃ h23
  have u12 := card_union_add_card_inter (through 𝓑 S₁) (through 𝓑 S₂)
  have hsub := union_subset (Cfg.through_subset_Q (𝓑 := 𝓑) x₁ y₁)
    (Cfg.through_subset_Q (𝓑 := 𝓑) x₂ y₂)
  have hf := h.f_le hxy
  have hq := h.hq
  rw [Cfg.core_card_through h₁, Cfg.core_card_through h₂] at u12
  have hrest := card_sdiff_add_card_eq_card hsub
  have h3 : through 𝓑 S₃ ⊆ (through 𝓑 S₁ ∩ through 𝓑 S₃) ∪ (through 𝓑 S₂ ∩ through 𝓑 S₃)
      ∪ (Q 𝓑 x y \ (through 𝓑 S₁ ∪ through 𝓑 S₂)) := by
    intro C hC
    have hCQ := Cfg.through_subset_Q (𝓑 := 𝓑) x₃ y₃ hC
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [Cfg.core_card_through h₃] at h4
  unfold f at hf
  omega

end Cfg2

end TripleCoverings
