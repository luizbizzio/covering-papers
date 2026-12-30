/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Section 5.1 of the note: the square incidence matrix `N`. Only the consequence that is used later
is proved: `|c · Δ c| ≤ (q + 1) |c| ^ 2` for every vector `c` on the blocks.

The note gets this from eigenvalues (`Δ = N⁻¹ Φ N`). Here it is a direct computation: `N` is
square and `Nᵀ` is injective, so `c = Nᵀ w` for a vector `w` on the points, and both sides are
written in terms of `w`, `Φ w` and `∑ w`.
-/
import TripleCoverings.TwoBasic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace TripleCoverings

open Finset

/-! ### Symmetric nonnegative kernels with constant row sum -/

section Kernel

variable {X : Type*} [Fintype X] {Φ : X → X → ℚ} {l : ℚ}

lemma kernel_sq (hs : ∀ x y, Φ x y = Φ y x) (hr : ∀ x, ∑ y, Φ x y = l) (w : X → ℚ) (t : ℚ) :
    ∑ x, ∑ y, Φ x y * (w x + t * w y) ^ 2
      = (1 + t ^ 2) * l * ∑ x, w x ^ 2 + 2 * t * ∑ x, w x * ∑ y, Φ x y * w y := by
  have e1 : ∑ x, ∑ y, Φ x y * w x ^ 2 = l * ∑ x, w x ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, hr]
  have e2 : ∑ x, ∑ y, Φ x y * w y ^ 2 = l * ∑ x, w x ^ 2 := by
    rw [sum_comm, ← e1]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs]
  have e3 : ∑ x, w x * ∑ y, Φ x y * w y = ∑ x, ∑ y, Φ x y * (w x * w y) := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have e4 : ∑ x, ∑ y, Φ x y * (w x + t * w y) ^ 2 = ∑ x, ∑ y, Φ x y * w x ^ 2
      + t ^ 2 * ∑ x, ∑ y, Φ x y * w y ^ 2 + 2 * t * ∑ x, ∑ y, Φ x y * (w x * w y) := by
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e4, e1, e2, e3]; ring

/-- `w · Φ w ≤ l |w| ^ 2`. -/
lemma kernel_le (h0 : ∀ x y, 0 ≤ Φ x y) (hs : ∀ x y, Φ x y = Φ y x) (hr : ∀ x, ∑ y, Φ x y = l)
    (w : X → ℚ) : ∑ x, w x * ∑ y, Φ x y * w y ≤ l * ∑ x, w x ^ 2 := by
  have h1 := kernel_sq hs hr w (-1)
  have h2 : 0 ≤ ∑ x, ∑ y, Φ x y * (w x + -1 * w y) ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (h0 x y) (sq_nonneg _)
  linarith

/-- `- l |w| ^ 2 ≤ w · Φ w`. -/
lemma kernel_ge (h0 : ∀ x y, 0 ≤ Φ x y) (hs : ∀ x y, Φ x y = Φ y x) (hr : ∀ x, ∑ y, Φ x y = l)
    (w : X → ℚ) : -(l * ∑ x, w x ^ 2) ≤ ∑ x, w x * ∑ y, Φ x y * w y := by
  have h1 := kernel_sq hs hr w 1
  have h2 : 0 ≤ ∑ x, ∑ y, Φ x y * (w x + 1 * w y) ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (h0 x y) (sq_nonneg _)
  linarith

/-- `|Φ w| ^ 2 ≤ l ^ 2 |w| ^ 2`. -/
lemma kernel_norm (h0 : ∀ x y, 0 ≤ Φ x y) (hs : ∀ x y, Φ x y = Φ y x)
    (hr : ∀ x, ∑ y, Φ x y = l) (w : X → ℚ) :
    ∑ x, (∑ y, Φ x y * w y) ^ 2 ≤ l ^ 2 * ∑ x, w x ^ 2 := by
  have h1 : ∀ x, (∑ y, Φ x y * w y) ^ 2 ≤ l * ∑ y, Φ x y * w y ^ 2 := fun x => by
    rw [← hr x]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => h0 x y)
      (fun y _ => mul_nonneg (h0 x y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
  refine (sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul, ← hr y]
  congr 1
  exact sum_congr rfl fun x _ => hs x y

end Kernel

variable {X : Type*} [DecidableEq X] [Fintype X]

omit [Fintype X] in
/-- `Δ`: the entry `s_{BC} - (q + 1)` outside the diagonal, and `0` on it. -/
def D (q : ℕ) (B C : Finset X) : ℤ := if B = C then 0 else (#(B ∩ C) : ℤ) - (q + 1)

/-- `Φ`: the entry `f_{xy}` outside the diagonal, and `0` on it. -/
def Phi (q : ℕ) (𝓑 : Finset (Finset X)) (x y : X) : ℚ := if x = y then 0 else (f q 𝓑 x y : ℚ)

omit [Fintype X] in
lemma D_comm (q : ℕ) (B C : Finset X) : D q B C = D q C B := by
  unfold D; rw [inter_comm]; simp only [eq_comm]

namespace Cfg2

variable {q : ℕ} {𝓑 : Finset (Finset X)}

lemma Phi_nonneg (h : Cfg2 q 𝓑) (x y : X) : 0 ≤ Phi q 𝓑 x y := by
  unfold Phi
  split_ifs with hxy
  · exact le_rfl
  · exact_mod_cast h.f_nonneg hxy

omit [Fintype X] in
lemma Phi_comm (x y : X) : Phi q 𝓑 x y = Phi q 𝓑 y x := by
  unfold Phi; rw [f_comm]; simp only [eq_comm]

lemma Phi_sum (h : Cfg2 q 𝓑) (x : X) : ∑ y, Phi q 𝓑 x y = q + 1 := by
  rw [← add_sum_erase _ _ (mem_univ x)]
  have h1 : ∑ y ∈ univ.erase x, Phi q 𝓑 x y = ∑ y ∈ univ.erase x, (f q 𝓑 x y : ℚ) :=
    sum_congr rfl fun y hy => by rw [Phi, ite_eq_right (ne_of_mem_erase hy).symm]
  have h2 : ((∑ y ∈ univ.erase x, f q 𝓑 x y : ℤ) : ℚ) = q + 1 := by rw [h.sum_f x]; push_cast; ring
  rw [h1, Phi, ite_eq_left rfl, zero_add, ← h2]
  push_cast; rfl

/-- `N Nᵀ = q ^ 2 I + (q + 1) J + Φ`, applied to a vector `w`. -/
lemma NNt (h : Cfg2 q 𝓑) (w : X → ℚ) (z : X) :
    ∑ B ∈ 𝓑 with z ∈ B, ∑ x ∈ B, w x
      = q ^ 2 * w z + (q + 1) * ∑ x, w x + ∑ x, Phi q 𝓑 z x * w x := by
  have e1 : ∑ B ∈ 𝓑 with z ∈ B, ∑ x ∈ B, w x
      = ∑ x, ∑ _B ∈ Q 𝓑 z x, w x := by
    refine sum_comm' fun B x => ?_
    simp only [mem_filter, mem_univ, mem_Q]; tauto
  have e2 : ∀ x, ∑ _B ∈ Q 𝓑 z x, w x
      = (if z = x then (q : ℚ) ^ 2 * w x else 0) + (q + 1) * w x + Phi q 𝓑 z x * w x := by
    intro x
    rw [sum_const, nsmul_eq_mul, Phi]
    split_ifs with hzx
    · subst hzx
      have h1 : #(Q 𝓑 z z) = cnt 𝓑 z := by simp [Q, cnt]
      have h2 : ((cnt 𝓑 z : ℤ) : ℚ) = (q : ℚ) ^ 2 + q + 1 := by rw [h.deg_eq]; push_cast; ring
      rw [h1]
      rw [Int.cast_natCast] at h2
      rw [h2]; ring
    · unfold f; push_cast; ring
  rw [e1, sum_congr rfl fun x _ => e2 x, sum_add_distrib, sum_add_distrib, ← mul_sum]
  simp

/-- `N` is square and `Nᵀ` is injective, so every vector on the blocks is `Nᵀ w`. -/
lemma exists_w (h : Cfg2 q 𝓑) (c : Finset X → ℚ) :
    ∃ w : X → ℚ, ∀ B ∈ 𝓑, c B = ∑ x ∈ B, w x := by
  let T : (X → ℚ) →ₗ[ℚ] (𝓑 → ℚ) :=
    { toFun := fun w B => ∑ x ∈ B.1, w x
      map_add' := fun a b => by ext B; simp [sum_add_distrib]
      map_smul' := fun t a => by ext B; simp [mul_sum] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hw' : ∀ B ∈ 𝓑, ∑ x ∈ B, w x = 0 := fun B hB => congrFun hw ⟨B, hB⟩
    have h1 : ∀ z, 0 = (q : ℚ) ^ 2 * w z + (q + 1) * ∑ x, w x + ∑ x, Phi q 𝓑 z x * w x :=
      fun z => by
        rw [← h.NNt w z]
        exact (sum_eq_zero fun B hB => hw' B (mem_filter.1 hB).1).symm
    have h2 : 0 = (q : ℚ) ^ 2 * ∑ z, w z ^ 2 + (q + 1) * (∑ x, w x) ^ 2
        + ∑ z, w z * ∑ x, Phi q 𝓑 z x * w x := by
      have e : ∑ z, w z * ((q : ℚ) ^ 2 * w z + (q + 1) * ∑ x, w x + ∑ x, Phi q 𝓑 z x * w x)
          = (q : ℚ) ^ 2 * ∑ z, w z ^ 2 + (q + 1) * (∑ x, w x) ^ 2
            + ∑ z, w z * ∑ x, Phi q 𝓑 z x * w x := by
        simp_rw [mul_add, sum_add_distrib]
        congr 2
        · rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
        · rw [← sum_mul]; ring
      rw [← e]
      exact (sum_eq_zero fun z _ => by rw [← h1 z, mul_zero]).symm
    have h3 := kernel_ge h.Phi_nonneg Phi_comm h.Phi_sum w
    have hq : (3 : ℚ) ≤ q := by exact_mod_cast h.hq
    have h4 : 0 ≤ ∑ z, w z ^ 2 := sum_nonneg fun z _ => sq_nonneg _
    have h5 : 0 ≤ ((q : ℚ) + 1) * (∑ x, w x) ^ 2 := by positivity
    have h6 : ∑ z, w z ^ 2 = 0 := by
      by_contra hne
      have h7 : 0 < ∑ z, w z ^ 2 := lt_of_le_of_ne h4 (Ne.symm hne)
      have h8 : 0 < ((q : ℚ) ^ 2 - (q + 1)) * ∑ z, w z ^ 2 := mul_pos (by nlinarith) h7
      linarith
    ext z
    have h7 := (sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (w z)).1 h6 z (mem_univ z)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h7
  have hcard : Module.finrank ℚ (X → ℚ) = Module.finrank ℚ (𝓑 → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have h1 := h.card_eq
    have h2 := h.cardX
    omega
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).1 hinj
    fun B => c B.1
  exact ⟨w, fun B hB => (congrFun hw ⟨B, hB⟩).symm⟩

/-- The two sides, written in terms of `w`. -/
lemma quad (h : Cfg2 q 𝓑) (c : Finset X → ℚ) (w : X → ℚ) (hw : ∀ B ∈ 𝓑, c B = ∑ x ∈ B, w x) :
    ∑ B ∈ 𝓑, c B ^ 2 = q ^ 2 * ∑ x, w x ^ 2 + (q + 1) * (∑ x, w x) ^ 2
        + ∑ x, w x * ∑ y, Phi q 𝓑 x y * w y ∧
    ∑ B ∈ 𝓑, ∑ C ∈ 𝓑, (D q B C : ℚ) * (c B * c C)
      = ∑ x, (∑ y, Phi q 𝓑 x y * w y) ^ 2 + q ^ 2 * ∑ x, w x * ∑ y, Phi q 𝓑 x y * w y
        + (q + 1) ^ 2 * (∑ x, w x) ^ 2 := by
  set σ := ∑ x, w x with hσ
  -- `N c`
  have hN : ∀ z, ∑ B ∈ 𝓑 with z ∈ B, c B
      = q ^ 2 * w z + (q + 1) * σ + ∑ x, Phi q 𝓑 z x * w x := fun z => by
    rw [← h.NNt w z]
    exact sum_congr rfl fun B hB => hw B (mem_filter.1 hB).1
  have hswap : ∀ F : X → Finset X → ℚ,
      ∑ B ∈ 𝓑, ∑ x ∈ B, F x B = ∑ x, ∑ B ∈ 𝓑 with x ∈ B, F x B := fun F => by
    refine sum_comm' fun B x => ?_
    simp only [mem_filter, mem_univ]; tauto
  -- sum of the squares
  have h1 : ∑ B ∈ 𝓑, c B ^ 2 = q ^ 2 * ∑ x, w x ^ 2 + (q + 1) * σ ^ 2
        + ∑ x, w x * ∑ y, Phi q 𝓑 x y * w y := by
    have e1 : ∑ B ∈ 𝓑, c B ^ 2 = ∑ B ∈ 𝓑, ∑ x ∈ B, w x * c B :=
      sum_congr rfl fun B hB => by rw [← sum_mul, ← hw B hB, sq]
    rw [e1, hswap]
    simp_rw [← mul_sum, hN, mul_add, sum_add_distrib]
    congr 2
    · rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    · rw [← sum_mul]; ring
  -- sum of the entries
  have h2 : ∑ B ∈ 𝓑, c B = ((q : ℚ) ^ 2 + q + 1) * σ := by
    have e : ∀ x, ∑ B ∈ 𝓑 with x ∈ B, w x = ((q : ℚ) ^ 2 + q + 1) * w x := fun x => by
      have h2 : ((cnt 𝓑 x : ℤ) : ℚ) = (q : ℚ) ^ 2 + q + 1 := by rw [h.deg_eq]; push_cast; ring
      rw [Int.cast_natCast] at h2
      rw [sum_const, nsmul_eq_mul, ← h2, cnt]
    rw [sum_congr rfl hw, hswap, sum_congr rfl fun x _ => e x, ← mul_sum]
  -- `|N c| ^ 2`
  have h3 : ∑ B ∈ 𝓑, ∑ C ∈ 𝓑, (#(B ∩ C) : ℚ) * (c B * c C)
      = ∑ z, (∑ B ∈ 𝓑 with z ∈ B, c B) ^ 2 := by
    have e1 : ∀ B ∈ 𝓑, ∑ C ∈ 𝓑, (#(B ∩ C) : ℚ) * (c B * c C)
        = ∑ z ∈ B, c B * ∑ C ∈ 𝓑 with z ∈ C, c C := by
      intro B _
      rw [← mul_sum, sum_comm' (t' := 𝓑) (s' := fun C => B ∩ C)]
      · rw [mul_sum]
        refine sum_congr rfl fun C _ => ?_
        rw [sum_const, nsmul_eq_mul]; ring
      · intro z C; simp only [mem_filter, mem_inter]; tauto
    rw [sum_congr rfl e1, hswap]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul, sq]
  have h4 : ∑ B ∈ 𝓑, ∑ C ∈ 𝓑, (D q B C : ℚ) * (c B * c C)
      = ∑ B ∈ 𝓑, ∑ C ∈ 𝓑, (#(B ∩ C) : ℚ) * (c B * c C)
        - (q + 1) * (∑ B ∈ 𝓑, c B) ^ 2 - q ^ 2 * ∑ B ∈ 𝓑, c B ^ 2 := by
    have e1 : ∀ B ∈ 𝓑, ∑ C ∈ 𝓑, (D q B C : ℚ) * (c B * c C)
        = ∑ C ∈ 𝓑, (#(B ∩ C) : ℚ) * (c B * c C) - (q + 1) * (c B * ∑ C ∈ 𝓑, c C)
          - q ^ 2 * c B ^ 2 := by
      intro B hB
      have e2 : ∀ C ∈ 𝓑, (D q B C : ℚ) * (c B * c C) = (#(B ∩ C) : ℚ) * (c B * c C)
          - (q + 1) * (c B * c C) - if B = C then (q : ℚ) ^ 2 * c C ^ 2 else 0 := by
        intro C hC
        unfold D
        split_ifs with hBC
        · subst hBC
          have h5 : ((#B : ℤ) : ℚ) = (q : ℚ) ^ 2 + q + 1 := by rw [h.sizez hB]; push_cast; ring
          rw [Int.cast_natCast] at h5
          rw [inter_self, h5]; push_cast; ring
        · push_cast; ring
      rw [sum_congr rfl e2, sum_sub_distrib, sum_sub_distrib, sum_ite_eq, ite_eq_left hB, mul_sum,
        mul_sum]
    rw [sum_congr rfl e1, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
    ring
  refine ⟨h1, ?_⟩
  rw [h4, h3, h2, h1]
  simp_rw [hN]
  have h5 : ∑ x, ∑ y, Phi q 𝓑 x y * w y = (q + 1) * σ := by
    rw [sum_comm, hσ, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, ← h.Phi_sum y]
    congr 1
    exact sum_congr rfl fun x _ => Phi_comm x y
  have h6 : ∑ z, ((q : ℚ) ^ 2 * w z + (q + 1) * σ + ∑ x, Phi q 𝓑 z x * w x) ^ 2
      = (q : ℚ) ^ 4 * ∑ z, w z ^ 2 + ((q + 1) * σ) ^ 2 * ∑ _z : X, 1
        + ∑ z, (∑ x, Phi q 𝓑 z x * w x) ^ 2 + 2 * q ^ 2 * ((q + 1) * σ) * ∑ z, w z
        + 2 * q ^ 2 * ∑ z, w z * ∑ x, Phi q 𝓑 z x * w x
        + 2 * ((q + 1) * σ) * ∑ z, ∑ x, Phi q 𝓑 z x * w x := by
    simp_rw [mul_sum (univ : Finset X) (fun z => w z ^ 2), mul_sum (univ : Finset X) (fun _ => (1 : ℚ)),
      mul_sum (univ : Finset X) (fun z => w z),
      mul_sum (univ : Finset X) (fun z => w z * ∑ x, Phi q 𝓑 z x * w x),
      mul_sum (univ : Finset X) (fun z => ∑ x, Phi q 𝓑 z x * w x), ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  have h7 : ∑ _z : X, (1 : ℚ) = (q : ℚ) ^ 3 + q ^ 2 + q := by
    have h8 := h.hX
    rw [sum_const, card_univ, h8, nsmul_eq_mul]; push_cast; ring
  rw [h6, h5, h7, ← hσ]
  ring

/-- `c · Δ c ≤ (q + 1) |c| ^ 2`: the matrix `(q + 1) I - Δ` is positive semidefinite. -/
theorem quad_le (h : Cfg2 q 𝓑) (c : Finset X → ℚ) :
    ∑ B ∈ 𝓑, ∑ C ∈ 𝓑, (D q B C : ℚ) * (c B * c C) ≤ (q + 1) * ∑ B ∈ 𝓑, c B ^ 2 := by
  obtain ⟨w, hw⟩ := h.exists_w c
  obtain ⟨h1, h2⟩ := h.quad c w hw
  rw [h1, h2]
  have h3 := kernel_le h.Phi_nonneg Phi_comm h.Phi_sum w
  have h4 := kernel_norm h.Phi_nonneg Phi_comm h.Phi_sum w
  have hq : (3 : ℚ) ≤ q := by exact_mod_cast h.hq
  have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℚ) ≤ (q : ℚ) ^ 2 - (q + 1) by nlinarith)
  linarith

/-- `- (q + 1) |c| ^ 2 ≤ c · Δ c`. -/
theorem quad_ge (h : Cfg2 q 𝓑) (c : Finset X → ℚ) :
    -((q + 1) * ∑ B ∈ 𝓑, c B ^ 2) ≤ ∑ B ∈ 𝓑, ∑ C ∈ 𝓑, (D q B C : ℚ) * (c B * c C) := by
  obtain ⟨w, hw⟩ := h.exists_w c
  obtain ⟨h1, h2⟩ := h.quad c w hw
  rw [h1, h2]
  have h3 := kernel_ge h.Phi_nonneg Phi_comm h.Phi_sum w
  have hq : (3 : ℚ) ≤ q := by exact_mod_cast h.hq
  have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℚ) ≤ (q : ℚ) ^ 2 - (q + 1) by nlinarith)
  have h6 : 0 ≤ ∑ x, ((q + 1) * w x + ∑ y, Phi q 𝓑 x y * w y) ^ 2 :=
    sum_nonneg fun x _ => sq_nonneg _
  have h7 : ∑ x, ((q + 1) * w x + ∑ y, Phi q 𝓑 x y * w y) ^ 2
      = ((q : ℚ) + 1) ^ 2 * ∑ x, w x ^ 2 + 2 * (q + 1) * ∑ x, w x * ∑ y, Phi q 𝓑 x y * w y
        + ∑ x, (∑ y, Phi q 𝓑 x y * w y) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have h8 : 0 ≤ ((q : ℚ) + 1) ^ 2 * (∑ x, w x) ^ 2 := by positivity
  linarith

end Cfg2

end TripleCoverings
