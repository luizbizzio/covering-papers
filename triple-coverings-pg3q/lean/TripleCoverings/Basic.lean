/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 3 of the note: setting, regularity and budgets (Lemma 3.1), for the first parameter pair
`v = q ^ 3 + q ^ 2`, `k = q ^ 2 + q`.
-/
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace TripleCoverings

open Finset

variable {X : Type*} [DecidableEq X]

/-- The number of members of `𝓠` that contain the point `z`. -/
def cnt (𝓠 : Finset (Finset X)) (z : X) : ℕ := #{B ∈ 𝓠 | z ∈ B}

/-- The blocks that contain both `x` and `y` (the set `Q_p` of the note, for `p = {x, y}`). -/
def Q (𝓑 : Finset (Finset X)) (x y : X) : Finset (Finset X) := {B ∈ 𝓑 | x ∈ B ∧ y ∈ B}

/-- `f_{xy} = λ_{xy} - (q + 1)`. -/
def f (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : ℤ := (#(Q 𝓑 x y) : ℤ) - (q + 1)

/-- `g_{pz} = μ_{pz} - 1` for `p = {x, y}`. -/
def g (𝓑 : Finset (Finset X)) (x y z : X) : ℤ := (cnt (Q 𝓑 x y) z : ℤ) - 1

/-- The points different from `x` and `y`. -/
def others [Fintype X] (x y : X) : Finset X := (univ.erase x).erase y

/-- The assumption for the contradiction: a triple covering with at most `q ^ 3 + q ^ 2 + q`
blocks. -/
structure Cfg [Fintype X] (q : ℕ) (𝓑 : Finset (Finset X)) : Prop where
  hq : 3 ≤ q
  hX : Fintype.card X = q ^ 3 + q ^ 2
  size : ∀ B ∈ 𝓑, #B = q ^ 2 + q
  cover : ∀ T : Finset X, #T = 3 → ∃ B ∈ 𝓑, T ⊆ B
  few : #𝓑 ≤ q ^ 3 + q ^ 2 + q

lemma sum_cnt (𝓠 : Finset (Finset X)) (A : Finset X) :
    ∑ z ∈ A, cnt 𝓠 z = ∑ B ∈ 𝓠, #(A ∩ B) := by
  simp_rw [cnt, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← card_filter, filter_mem_eq_inter]

lemma mem_Q {𝓑 : Finset (Finset X)} {x y : X} {B : Finset X} :
    B ∈ Q 𝓑 x y ↔ B ∈ 𝓑 ∧ x ∈ B ∧ y ∈ B := by simp [Q]

lemma Q_comm (𝓑 : Finset (Finset X)) (x y : X) : Q 𝓑 x y = Q 𝓑 y x := by
  ext B; simp only [mem_Q]; tauto

lemma f_comm (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : f q 𝓑 x y = f q 𝓑 y x := by
  simp only [f, Q_comm 𝓑 x y]

lemma cnt_eq_card_Q (𝓑 : Finset (Finset X)) (x y : X) :
    cnt {B ∈ 𝓑 | x ∈ B} y = #(Q 𝓑 x y) := by
  rw [cnt, filter_filter, Q]

variable [Fintype X]

lemma mem_others {x y z : X} : z ∈ others x y ↔ z ≠ y ∧ z ≠ x := by simp [others]

lemma card_others {x y : X} (h : x ≠ y) : (#(others x y) : ℤ) = Fintype.card X - 2 := by
  have h1 : y ∈ (univ : Finset X).erase x := by simp [h.symm]
  have h2 := card_erase_add_one h1
  have h3 := card_erase_add_one (mem_univ x)
  rw [card_univ] at h3
  unfold others
  omega

namespace Cfg

variable {q : ℕ} {𝓑 : Finset (Finset X)}

omit [DecidableEq X] in
lemma hqz (h : Cfg q 𝓑) : (3 : ℤ) ≤ q := by exact_mod_cast h.hq

lemma g_nonneg (h : Cfg q 𝓑) {x y z : X} (hxy : x ≠ y) (hz : z ∈ others x y) :
    0 ≤ g 𝓑 x y z := by
  rw [mem_others] at hz
  obtain ⟨B, hB, hT⟩ := h.cover {x, y, z} (card_eq_three.2 ⟨x, y, z, hxy, hz.2.symm, hz.1.symm, rfl⟩)
  have : 0 < cnt (Q 𝓑 x y) z := by
    refine card_pos.2 ⟨B, ?_⟩
    simp only [mem_filter, mem_Q]
    exact ⟨⟨hB, hT (by simp), hT (by simp)⟩, hT (by simp)⟩
  unfold g; omega

/-- Counting the points other than `x, y` in the blocks through `x, y`. -/
lemma sum_mu (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) :
    ∑ z ∈ others x y, (cnt (Q 𝓑 x y) z : ℤ) = #(Q 𝓑 x y) * ((q : ℤ) ^ 2 + q - 2) := by
  rw [← Nat.cast_sum, sum_cnt, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_eq_card_nsmul fun B hB => ?_
  obtain ⟨hB, hx, hy⟩ := mem_Q.1 hB
  have e : others x y ∩ B = (B.erase x).erase y := by
    ext z; simp only [mem_inter, mem_others, mem_erase]; tauto
  have h1 := card_erase_add_one (mem_erase.2 ⟨hxy.symm, hy⟩)
  have h2 := card_erase_add_one hx
  have h3 := h.size B hB
  rw [e]
  have : (#((B.erase x).erase y) : ℤ) + 2 = #B := by omega
  rw [h3] at this
  push_cast at this
  linarith

/-- Every pair lies in at least `q + 1` blocks. -/
lemma f_nonneg (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) : 0 ≤ f q 𝓑 x y := by
  have h1 := h.sum_mu hxy
  have h2 : ∑ z ∈ others x y, (1 : ℤ) ≤ ∑ z ∈ others x y, (cnt (Q 𝓑 x y) z : ℤ) :=
    sum_le_sum fun z hz => by have := h.g_nonneg hxy hz; unfold g at this; linarith
  rw [sum_const, nsmul_eq_mul, mul_one, card_others hxy, h.hX, h1] at h2
  push_cast at h2
  have hq := h.hqz
  unfold f
  by_contra hc
  have h3 : (#(Q 𝓑 x y) : ℤ) ≤ q := by linarith
  have h4 : (#(Q 𝓑 x y) : ℤ) * ((q : ℤ) ^ 2 + q - 2) ≤ q * ((q : ℤ) ^ 2 + q - 2) :=
    mul_le_mul_of_nonneg_right h3 (by nlinarith)
  nlinarith

/-- Counting the points other than `x` in the blocks through `x`. -/
lemma sum_lam (h : Cfg q 𝓑) (x : X) :
    ∑ y ∈ univ.erase x, (#(Q 𝓑 x y) : ℤ) = cnt 𝓑 x * ((q : ℤ) ^ 2 + q - 1) := by
  simp_rw [← cnt_eq_card_Q]
  rw [← Nat.cast_sum, sum_cnt, Nat.cast_sum, cnt, ← nsmul_eq_mul]
  refine sum_eq_card_nsmul fun B hB => ?_
  obtain ⟨hB, hx⟩ := mem_filter.1 hB
  have e : univ.erase x ∩ B = B.erase x := by
    ext z; simp only [mem_inter, mem_erase, mem_univ]; tauto
  have h2 := card_erase_add_one hx
  have h3 := h.size B hB
  rw [e]
  have : (#(B.erase x) : ℤ) + 1 = #B := by omega
  rw [h3] at this
  push_cast at this
  linarith

lemma card_erase_univ (h : Cfg q 𝓑) (x : X) :
    (#((univ : Finset X).erase x) : ℤ) = (q : ℤ) ^ 3 + q ^ 2 - 1 := by
  have h3 := card_erase_add_one (mem_univ x)
  rw [card_univ, h.hX] at h3
  have : (#((univ : Finset X).erase x) : ℤ) + 1 = (q : ℤ) ^ 3 + q ^ 2 := by exact_mod_cast h3
  linarith

lemma sum_f_aux (h : Cfg q 𝓑) (x : X) :
    ∑ y ∈ univ.erase x, f q 𝓑 x y
      = cnt 𝓑 x * ((q : ℤ) ^ 2 + q - 1) - (q + 1) * ((q : ℤ) ^ 3 + q ^ 2 - 1) := by
  unfold f
  rw [sum_sub_distrib, h.sum_lam, sum_const, nsmul_eq_mul, h.card_erase_univ]
  ring

lemma deg_ge (h : Cfg q 𝓑) (x : X) : (q : ℤ) ^ 2 + q + 1 ≤ cnt 𝓑 x := by
  have h1 := h.sum_f_aux x
  have h2 : 0 ≤ ∑ y ∈ univ.erase x, f q 𝓑 x y :=
    sum_nonneg fun y hy => h.f_nonneg (ne_of_mem_erase hy).symm
  have hq := h.hqz
  by_contra hc
  have h3 : (cnt 𝓑 x : ℤ) ≤ (q : ℤ) ^ 2 + q := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℤ) ≤ (q : ℤ) ^ 2 + q - 1 by nlinarith)
  nlinarith

lemma sum_deg (h : Cfg q 𝓑) : ∑ x, (cnt 𝓑 x : ℤ) = #𝓑 * ((q : ℤ) ^ 2 + q) := by
  rw [← Nat.cast_sum, sum_cnt, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_eq_card_nsmul fun B hB => ?_
  rw [univ_inter, h.size B hB]; push_cast; ring

/-- Every point lies in exactly `q ^ 2 + q + 1` blocks. -/
lemma deg_eq (h : Cfg q 𝓑) (x : X) : (cnt 𝓑 x : ℤ) = (q : ℤ) ^ 2 + q + 1 := by
  have h1 : ∑ x : X, ((q : ℤ) ^ 2 + q + 1) = ∑ x, (cnt 𝓑 x : ℤ) := by
    refine le_antisymm (sum_le_sum fun x _ => h.deg_ge x) ?_
    rw [h.sum_deg, sum_const, nsmul_eq_mul, card_univ, h.hX]
    have h2 : (#𝓑 : ℤ) ≤ (q : ℤ) ^ 3 + q ^ 2 + q := by exact_mod_cast h.few
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ (q : ℤ) ^ 2 + q by positivity)
    push_cast
    nlinarith
  exact ((sum_eq_sum_iff_of_le fun x _ => h.deg_ge x).1 h1 x (mem_univ x)).symm

/-- There are exactly `q ^ 3 + q ^ 2 + q` blocks. -/
lemma card_eq (h : Cfg q 𝓑) : (#𝓑 : ℤ) = (q : ℤ) ^ 3 + q ^ 2 + q := by
  have h1 := h.sum_deg
  simp_rw [h.deg_eq] at h1
  rw [sum_const, nsmul_eq_mul, card_univ, h.hX] at h1
  push_cast at h1
  have hq := h.hqz
  have h2 : (0 : ℤ) < (q : ℤ) ^ 2 + q := by positivity
  refine mul_right_cancel₀ h2.ne' ?_
  linarith

/-- First budget: `∑_{y ≠ x} f_{xy} = q`. -/
lemma sum_f (h : Cfg q 𝓑) (x : X) : ∑ y ∈ univ.erase x, f q 𝓑 x y = q := by
  rw [h.sum_f_aux, h.deg_eq]; ring

lemma f_le (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) : f q 𝓑 x y ≤ q := by
  rw [← h.sum_f x]
  exact single_le_sum (f := fun y => f q 𝓑 x y)
    (fun y hy => h.f_nonneg (ne_of_mem_erase hy).symm) (by simp [hxy.symm])

/-- Second budget: `∑_z g_{pz} = D_f` with `D_f = q (q - 1) + (k - 2) f`. -/
lemma sum_g (h : Cfg q 𝓑) {x y : X} (hxy : x ≠ y) :
    ∑ z ∈ others x y, g 𝓑 x y z = q * ((q : ℤ) - 1) + ((q : ℤ) ^ 2 + q - 2) * f q 𝓑 x y := by
  unfold g f
  rw [sum_sub_distrib, h.sum_mu hxy, sum_const, nsmul_eq_mul, card_others hxy, h.hX]
  push_cast; ring

end Cfg

end TripleCoverings
