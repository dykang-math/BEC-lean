module

public import Papers.Paper01.Statements

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

/-- The BEC bound for all orders, provided both maximum degrees are at least D. -/
def LargeDegreeBECAt (D : ℕ) : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      D ≤ d H F → (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1 → Packs H F

def LargeDegreeBEC : Prop := ∃ D : ℕ, LargeDegreeBECAt D

section

variable {V W : Type*} [Fintype V] [Fintype W] (H : SimpleGraph V) (F : SimpleGraph W)
  [DecidableRel H.Adj] [DecidableRel F.Adj]

theorem bec_product_eq :
    (H.maxDegree + 1) * (F.maxDegree + 1) = (d H F + 1) * (b H F + 1) := by
  rcases le_total H.maxDegree F.maxDegree with h | h
  · rw [d, b, min_eq_left h, max_eq_right h]
  · rw [d, b, min_eq_right h, max_eq_left h, Nat.mul_comm]

theorem degree_sq_le_order_of_bec {n : ℕ}
    (h : (H.maxDegree + 1) * (F.maxDegree + 1) ≤ n + 1) : d H F ^ 2 ≤ n := by
  rw [bec_product_eq, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h
  rw [sq]
  exact (Nat.mul_le_mul_left _ (show d H F ≤ b H F from min_le_max)).trans (by omega)

end

theorem largeDegreeBECAt_of_mainAt {n₀ : ℕ} (h : MainAt n₀) :
    LargeDegreeBECAt ⌈Real.sqrt n₀⌉₊ := by
  intro n V W _ _ hV hW H F _ _ hd hbec
  have hs : (n₀ : ℝ) ≤ (d H F : ℝ) ^ 2 := (Real.sqrt_le_iff.mp (Nat.ceil_le.mp hd)).2
  have hn : n₀ ≤ d H F ^ 2 := by exact_mod_cast hs
  exact h n (hn.trans (degree_sq_le_order_of_bec H F hbec)) V W hV hW H F hbec

theorem largeDegreeBEC_of_theorem11 (h : Theorem11) : LargeDegreeBEC := by
  obtain ⟨n₀, _, hmain⟩ := h
  exact ⟨⌈Real.sqrt n₀⌉₊, largeDegreeBECAt_of_mainAt hmain⟩

end Papers.Paper01
