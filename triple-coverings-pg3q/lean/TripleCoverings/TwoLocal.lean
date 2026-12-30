/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 5.4 of the note: the shared charges and the local bound (Lemma 5.3).
-/
import TripleCoverings.TwoOrdinary
import TripleCoverings.Charging

namespace TripleCoverings

open Finset

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The number of ordered positive pairs in `S`, that is, `2 P` in the note. -/
def rho (q : ℕ) (𝓑 : Finset (Finset X)) (S : Finset X) : ℕ :=
  #{p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 ≠ 0}

/-- Twice the charge `j_p` of the note: every core shares its tight pairs equally among the
positive pairs of its common set. -/
noncomputable def jj (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : ℚ :=
  ∑ S ∈ cores q 𝓑 with x ∈ S ∧ y ∈ S, 2 * (tau q 𝓑 S : ℚ) / rho q 𝓑 S

lemma rho_eq (S : Finset X) (q : ℕ) (𝓑 : Finset (Finset X)) :
    ({p ∈ {p ∈ pairs X | ¬ f q 𝓑 p.1 p.2 = 0} | p.1 ∈ S ∧ p.2 ∈ S} : Finset (X × X)).card
      = rho q 𝓑 S := by
  rw [rho, filter_filter]
  congr 1
  ext p; simp only [mem_filter]; tauto

namespace Cfg2

variable {q : ℕ} {𝓑 : Finset (Finset X)}

lemma tau_add_rho {S : Finset X} (hS : IsCore q 𝓑 S) :
    (tau q 𝓑 S : ℤ) + rho q 𝓑 S = q * (q + 1) := by
  have hc := core_card hS
  have h1 : tau q 𝓑 S + rho q 𝓑 S = #S.offDiag := by
    have e : S.offDiag = {p ∈ pairs X | p.1 ∈ S ∧ p.2 ∈ S} := by
      ext p; rw [mem_offDiag, mem_filter, mem_pairs]; tauto
    have e2 := card_filter_add_card_filter_not (s := {p ∈ pairs X | p.1 ∈ S ∧ p.2 ∈ S})
      fun p => f q 𝓑 p.1 p.2 = 0
    rw [filter_filter, filter_filter] at e2
    rw [e]
    exact e2
  have h2 : (((q + 1) * (q + 1) - (q + 1) : ℕ) : ℤ) = q * (q + 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  rw [offDiag_card, hc] at h1
  rw [← h2, ← h1]; push_cast; ring

/-- If all pairs in `T ⊆ S` are positive, they count in `rho`. -/
lemma le_rho {S T : Finset X} (hTS : T ⊆ S)
    (hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → f q 𝓑 a b ≠ 0) : (#T : ℤ) * (#T - 1) ≤ rho q 𝓑 S := by
  have hsub : T.offDiag ⊆ {p ∈ pairs X | (p.1 ∈ S ∧ p.2 ∈ S) ∧ f q 𝓑 p.1 p.2 ≠ 0} := by
    intro p hp
    have h1 := mem_offDiag.1 hp
    exact mem_filter.2 ⟨mem_pairs.2 h1.2.2, ⟨hTS h1.1, hTS h1.2.1⟩, hT _ h1.1 _ h1.2.1 h1.2.2⟩
  have h1 := card_le_card hsub
  rw [offDiag_card] at h1
  have h2 : ((#T * #T - #T : ℕ) : ℤ) = #T * (#T - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  rw [← h2]
  exact_mod_cast h1

lemma two_le_rho (h : Cfg2 q 𝓑) {S : Finset X} (hS : IsCore q 𝓑 S) : (2 : ℤ) ≤ rho q 𝓑 S := by
  obtain ⟨a, ha, b, hb, hab, hf⟩ := h.core_pos hS
  have h1 := le_rho (T := {a, b}) (S := S) (q := q) (𝓑 := 𝓑)
    (by simp [insert_subset_iff, ha, hb]) (by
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

/-- One core gives a positive pair at most `c - 1` (doubled: `q (q + 1) - 2`). -/
lemma share_le (h : Cfg2 q 𝓑) {S : Finset X} (hS : IsCore q 𝓑 S) :
    2 * (tau q 𝓑 S : ℚ) / rho q 𝓑 S ≤ q * (q + 1) - 2 := by
  have h1 : (2 : ℚ) ≤ rho q 𝓑 S := by exact_mod_cast h.two_le_rho hS
  have h2 : (tau q 𝓑 S : ℚ) + rho q 𝓑 S = q * (q + 1) := by exact_mod_cast tau_add_rho hS
  have h3 : (0 : ℚ) ≤ tau q 𝓑 S := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma mem_cores_filter {S : Finset X} {x y : X} :
    S ∈ {S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} ↔ IsCore q 𝓑 S ∧ x ∈ S ∧ y ∈ S := by
  rw [mem_filter, mem_cores]

omit [Fintype X] in
/-- `Δ` summed over a set of blocks with one more block. -/
lemma DD_insert {T : Finset (Finset X)} {E : Finset X} (hE : E ∉ T) :
    DD q (insert E T) = DD q T + 2 * ∑ B ∈ T, D q B E := by
  have e : ∑ B ∈ T, D q E B = ∑ B ∈ T, D q B E := sum_congr rfl fun B _ => D_comm _ _ _
  have e0 : D q E E = 0 := by unfold D; simp
  rw [DD, DD, sum_product, sum_product, sum_insert hE, sum_insert hE, e0, e,
    sum_congr rfl fun B _ => sum_insert (f := fun C => D q B C) hE, sum_add_distrib]
  ring

/-- Lemma 5.3, inside, `f = 1`. -/
theorem local_inside_one (h : Cfg2 q 𝓑) {x y : X} (hxy : x ≠ y) (hf : f q 𝓑 x y = 1)
    {S : Finset X} (hS : IsCore q 𝓑 S) (hx : x ∈ S) (hy : y ∈ S) :
    (dd q 𝓑 x y : ℚ) + 2 * (tau q 𝓑 S : ℚ) / rho q 𝓑 S ≤ (q + 1) * (q + 2) := by
  have hq := h.hqz
  have hsub : through 𝓑 S ⊆ Q 𝓑 x y := Cfg.through_subset_Q hx hy
  have hT := Cfg.core_card_through hS
  have hTB : through 𝓑 S ⊆ 𝓑 := filter_subset _ _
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
  set t := ∑ B ∈ through 𝓑 S, D q B E with ht
  have hdd : dd q 𝓑 x y = 2 + 2 * t := by rw [dd, hQ, DD_insert hET, h.DD_core hS]
  -- `t = q (m - 1) + ε`
  set m := #(S ∩ E) with hm
  have hm2 : (2 : ℤ) ≤ m := by
    have : #({x, y} : Finset X) ≤ #(S ∩ E) := card_le_card fun z hz => by
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_inter.2 ⟨hx, hxE⟩
      · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hy, hyE⟩
    rw [card_pair hxy] at this
    exact_mod_cast this
  have htm : t ≤ q * (m - 1) + 1 := by
    obtain ⟨e, he, h1, h2⟩ := h.core_exc hS
    have e1 : t = ∑ B ∈ through 𝓑 S, (#(E ∩ B) : ℤ) - (q + 1) * (q + 1) := by
      have : ∀ B ∈ through 𝓑 S, D q B E = (#(E ∩ B) : ℤ) - (q + 1) := fun B hB => by
        rw [D, ite_eq_right fun h0 : B = E => hET (h0 ▸ hB), inter_comm]
      rw [ht, sum_congr rfl this, sum_sub_distrib, sum_const, hT, nsmul_eq_mul]
      push_cast; ring
    have e2 : ∑ B ∈ through 𝓑 S, (#(E ∩ B) : ℤ) = ∑ z ∈ E, (cnt (through 𝓑 S) z : ℤ) := by
      rw [← Nat.cast_sum, ← sum_cnt, Nat.cast_sum]
    have e3 : ∀ z ∈ E, (cnt (through 𝓑 S) z : ℤ)
        = 1 + (if z ∈ S then (q : ℤ) else 0) + if z = e then 1 else 0 := by
      intro z _
      by_cases hz : z ∈ S
      · have hze : z ≠ e := fun h0 => he (h0 ▸ hz)
        rw [cnt, filter_true_of_mem fun B hB => (mem_through.1 hB).2 hz, hT]
        simp only [hz, hze, ite_true, ite_false]; push_cast; ring
      · by_cases hze : z = e
        · subst hze; rw [h1]; simp [hz]
        · rw [h2 z hz hze]; simp [hz, hze]
    have e4 : ∑ z ∈ E, (if z = e then (1 : ℤ) else 0) ≤ 1 := by
      rw [sum_ite_eq']; split_ifs <;> norm_num
    have e5 : ∑ z ∈ E, (if z ∈ S then (q : ℤ) else 0) = m * q := by
      rw [sum_ite_mem, sum_const, nsmul_eq_mul, hm, inter_comm]
    have e6 := h.sizez hEB
    rw [e1, e2, sum_congr rfl e3, sum_add_distrib, sum_add_distrib, e5, sum_const, nsmul_eq_mul,
      mul_one, e6]
    linarith
  -- all pairs in `S ∩ E` are positive
  have hrm : (m : ℤ) * (m - 1) ≤ rho q 𝓑 S := le_rho inter_subset_left (by
    intro a ha b hb _ h0
    rw [mem_inter] at ha hb
    exact hET (Cfg.core_Q_eq hS ha.1 hb.1 h0 ▸ mem_Q.2 ⟨hEB, ha.2, hb.2⟩))
  -- Cauchy–Schwarz for the form
  have hcs : t ^ 2 ≤ (q + 1) ^ 3 - 2 * (q + 1) := by
    have hd : Disjoint (through 𝓑 S) {E} := disjoint_singleton_right.2 hET
    have h1 := (h.form_bound hTB (singleton_subset_iff.2 hEB) hd (q + 1) t).1
    have e1 : ∑ r ∈ through 𝓑 S ×ˢ {E}, D q r.1 r.2 = t := by
      rw [sum_product, ht]; exact sum_congr rfl fun B _ => sum_singleton _ _
    have e2 : DD q ({E} : Finset (Finset X)) = 0 := by simp [DD, D]
    rw [e1, e2, h.DD_core hS, hT, card_singleton] at h1
    have h2 : (q + 1) * t ^ 2 ≤ (q + 1) * ((q + 1) ^ 3 - 2 * ((q : ℤ) + 1)) := by
      have h3 : ((q : ℚ) + 1) * t ^ 2 ≤ (q + 1) * ((q + 1) ^ 3 - 2 * (q + 1)) := by
        push_cast at h1; linarith
      exact_mod_cast h3
    exact le_of_mul_le_mul_left h2 (by linarith)
  -- conclusion
  set P := rho q 𝓑 S with hP
  have hP2 : (2 : ℤ) ≤ P := h.two_le_rho hS
  have hPt : (tau q 𝓑 S : ℤ) + P = q * (q + 1) := tau_add_rho hS
  have hfin : (2 + 2 * t) * P + 2 * (tau q 𝓑 S : ℤ) ≤ (q + 1) * (q + 2) * P := by
    have e1 : (tau q 𝓑 S : ℤ) = q * (q + 1) - P := by linarith
    rw [e1]
    rcases le_or_gt (P : ℤ) (q + 1) with hc | hc
    · have h1 : 2 * t ≤ q * P + 2 := by
        have h2 : 2 * ((m : ℤ) - 1) ≤ P := by nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ q by linarith)
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ P by linarith)
      have h3 : 0 ≤ (q : ℤ) * (((P : ℤ) - 2) * (q + 1 - P)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      linarith
    · have h1 : 2 * t ≤ (q + 1) * q + 2 := by
        by_contra hcon
        have h2 : ((q : ℤ) + 1) * q + 3 ≤ 2 * t := by omega
        have h3 : (((q : ℤ) + 1) * q + 3) ^ 2 ≤ (2 * t) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        have h4 : (((q : ℤ) + 1) * q + 3) ^ 2 ≤ 4 * ((q + 1) ^ 3 - 2 * (q + 1)) := by linarith
        obtain ⟨a, ha⟩ : ∃ a : ℤ, (q : ℤ) = a + 3 := ⟨q - 3, by ring⟩
        rw [ha] at h4 hq
        have ha0 : 0 ≤ a := by linarith
        have h5 : 0 < ((a + 3 + 1) * (a + 3) + 3) ^ 2 - 4 * ((a + 3 + 1) ^ 3 - 2 * (a + 3 + 1)) := by
          ring_nf
          positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ P by linarith)
      have h3 : (q : ℤ) * (q + 1) ≤ q * P := mul_le_mul_of_nonneg_left hc.le (by linarith)
      linarith
  have hP0 : (0 : ℚ) < P := by
    have : (0 : ℤ) < P := by linarith
    exact_mod_cast this
  have hfin' : (2 + 2 * (t : ℚ)) * P + 2 * (tau q 𝓑 S : ℚ) ≤ (q + 1) * (q + 2) * P := by
    exact_mod_cast hfin
  rw [hdd]
  push_cast
  have e : (2 + 2 * (t : ℚ)) + 2 * (tau q 𝓑 S : ℚ) / P
      = ((2 + 2 * (t : ℚ)) * P + 2 * (tau q 𝓑 S : ℚ)) / P := by
    field_simp
  rw [e, div_le_iff₀ hP0]
  exact hfin'

/-- Lemma 5.3: `d_p + j_p ≤ f_p W`, strictly if `f_p ≥ 2`. Here both sides are doubled. -/
theorem local_bound (h : Cfg2 q 𝓑) {x y : X} (hxy : x ≠ y) (hf : 0 < f q 𝓑 x y) :
    (dd q 𝓑 x y : ℚ) + jj q 𝓑 x y ≤ (q + 1) * (q + 2) * f q 𝓑 x y ∧
      (2 ≤ f q 𝓑 x y → (dd q 𝓑 x y : ℚ) + jj q 𝓑 x y < (q + 1) * (q + 2) * f q 𝓑 x y) := by
  have hq : (3 : ℚ) ≤ q := by exact_mod_cast h.hq
  have hdd : (dd q 𝓑 x y : ℚ)
      ≤ (q + 1) * (q + 2) * f q 𝓑 x y - (f q 𝓑 x y - 1) * (q + 1) ^ 2 := by
    exact_mod_cast h.dd_le x y
  have hterm : ∀ S ∈ {S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S},
      2 * (tau q 𝓑 S : ℚ) / rho q 𝓑 S ≤ q * (q + 1) - 2 := fun S hS =>
    h.share_le (mem_cores_filter.1 hS).1
  -- the case `f ≥ 2`
  have hstrict : 2 ≤ f q 𝓑 x y →
      (dd q 𝓑 x y : ℚ) + jj q 𝓑 x y < (q + 1) * (q + 2) * f q 𝓑 x y := by
    intro hf2
    have hf2' : (2 : ℚ) ≤ f q 𝓑 x y := by exact_mod_cast hf2
    suffices hj : jj q 𝓑 x y < (f q 𝓑 x y - 1) * ((q : ℚ) + 1) ^ 2 by linarith
    have hsum : jj q 𝓑 x y
        ≤ (#{S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} : ℚ) * (q * (q + 1) - 2) := by
      rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hterm
    have hpos : (0 : ℚ) ≤ q * (q + 1) - 2 := by nlinarith
    rcases lt_or_ge (f q 𝓑 x y) q with hlt | hge
    · -- at most one core
      have hc1 : #{S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} ≤ 1 := by
        rw [card_le_one]
        intro S hS S' hS'
        obtain ⟨c, hx, hy⟩ := mem_cores_filter.1 hS
        obtain ⟨c', hx', hy'⟩ := mem_cores_filter.1 hS'
        exact h.core_unique c c' hx hy hx' hy' hlt
      have hc1' : (#{S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} : ℚ) ≤ 1 := by exact_mod_cast hc1
      have h1 := mul_le_mul_of_nonneg_right hc1' hpos
      have h2 : 1 * ((q : ℚ) + 1) ^ 2 ≤ (f q 𝓑 x y - 1) * ((q : ℚ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    · -- at most two cores, and `f ≥ q ≥ 3`
      have hc2 : #{S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} ≤ 2 := by
        by_contra! hcon
        obtain ⟨S₁, S₂, S₃, m₁, m₂, m₃, h12, h13, h23⟩ := two_lt_card_iff.1 hcon
        obtain ⟨c₁, x₁, y₁⟩ := mem_cores_filter.1 m₁
        obtain ⟨c₂, x₂, y₂⟩ := mem_cores_filter.1 m₂
        obtain ⟨c₃, x₃, y₃⟩ := mem_cores_filter.1 m₃
        exact h.core_not_three c₁ c₂ c₃ h12 h13 h23 hxy x₁ y₁ x₂ y₂ x₃ y₃
      have hc2' : (#{S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} : ℚ) ≤ 2 := by exact_mod_cast hc2
      have h1 := mul_le_mul_of_nonneg_right hc2' hpos
      have hf3 : (q : ℚ) ≤ f q 𝓑 x y := by exact_mod_cast hge
      have h2 : 2 * ((q : ℚ) + 1) ^ 2 ≤ (f q 𝓑 x y - 1) * ((q : ℚ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
  refine ⟨?_, hstrict⟩
  rcases eq_or_lt_of_le (show 1 ≤ f q 𝓑 x y by omega) with h1 | h1
  · -- `f = 1`
    rcases eq_empty_or_nonempty {S ∈ cores q 𝓑 | x ∈ S ∧ y ∈ S} with he | ⟨S, hS⟩
    · have h0 : jj q 𝓑 x y = 0 := by rw [jj, he, sum_empty]
      rw [h0, add_zero]
      rw [← h1] at hdd ⊢
      push_cast at hdd ⊢
      linarith
    · obtain ⟨hc, hx, hy⟩ := mem_cores_filter.1 hS
      have h0 : jj q 𝓑 x y = 2 * (tau q 𝓑 S : ℚ) / rho q 𝓑 S := by
        rw [jj, ← sum_singleton (fun S => 2 * (tau q 𝓑 S : ℚ) / rho q 𝓑 S) S]
        congr 1
        refine eq_singleton_iff_unique_mem.2 ⟨hS, fun S' hS' => ?_⟩
        obtain ⟨hc', hx', hy'⟩ := mem_cores_filter.1 hS'
        have hq' := h.hqz
        exact h.core_unique hc' hc hx' hy' hx hy (by omega)
      rw [h0, ← h1]
      push_cast
      rw [mul_one]
      exact h.local_inside_one hxy h1.symm hc hx hy
  · exact (hstrict (by omega)).le

end Cfg2

end TripleCoverings
