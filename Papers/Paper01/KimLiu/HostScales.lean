module

public import Papers.Paper01.KimLiu.HostPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {d n k l b : ℕ}

theorem double_div (hk : 1 ≤ k) (hn : k ≤ n) : n ≤ 2*k*(n/k) := by
  have h := Nat.div_add_mod n k
  have hq := Nat.mod_lt n hk
  have hu : k ≤ k*(n/k) := Nat.le_mul_of_pos_right _
    ((Nat.le_div_iff_mul_le hk).mpr (by simpa using hn : 1*k ≤ n))
  rw [mul_assoc]
  omega

theorem shrink (h : k*l ≤ b) (hl : 0 < l) :
    k * (n/b) ≤ n/l := by
  apply (Nat.le_div_iff_mul_le hl).mpr
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le n b)

/-- Fix the next sparsity scale k first. The cost function may demand
arbitrarily large fixed separation from the final order. -/
theorem bracket (hd : 2 ≤ d) (hk : 0 < k) (C : ℕ → ℕ) :
    ∃ K ≥ k, ∀ n ≥ K, ∃ a h,
      Scales d n ((n+1)/(d+1)) (n/K) a h (n/k) ∧
      C (2*k) * h ≤ n ∧ C (2*k) ≤ n := by
  let r := d+1
  let B := 100*r*r + 100*r*k + C (2*k) + 1
  let A := 100*r*r*B + 1
  let K := 2*r*(2*A)*(2*A) + A + r*A + k + C (2*k)
  refine ⟨K,by unfold K; omega,fun n hn => ⟨n/A,n/B,?_,?_,?_⟩⟩
  · have ha : 0 < A := Nat.succ_pos _
    have hb : 0 < B := Nat.succ_pos _
    have hK : 0 < K := by unfold K; omega
    have hn' : A ≤ n := by unfold K at hn; omega
    refine ⟨hd,rfl,(Nat.le_div_iff_mul_le hK).mpr (by simpa using hn),?_,?_,?_,?_,?_,?_⟩
    · exact Nat.div_le_div_left (by unfold K; omega) ha
    · apply (Nat.le_div_iff_mul_le ha).mpr
      change r*A ≤ n
      unfold K at hn
      omega
    · have hx : 2*r*(2*A)*(2*A) * (n/K) ≤ n := by
        exact (Nat.mul_le_mul_right _ (show 2*r*(2*A)*(2*A) ≤ K by unfold K; omega)).trans
          (Nat.mul_div_le n K)
      have hy := double_div ha hn'
      have hsmall : 2*r*(2*A)*(2*A) * (n/K) ≤ 2*A*(n/A) := hx.trans hy
      have hsmall' : 2*r*(2*A)*(n/K) ≤ n/A := by
        apply le_of_mul_le_mul_left _ (show 0 < 2*A by omega)
        rw [← mul_assoc, mul_comm (2*A) (2*r*(2*A))]
        exact hsmall
      calc
        _ ≤ r * ((2*A*(n/A)) * (2*(n/K))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hy)
        _ = 2*r*(2*A)*(n/K)*(n/A) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hsmall'
    · rw [← mul_assoc]
      exact shrink (show 100*r*r*B ≤ A by unfold A; omega) hb
    · exact le_trans (shrink (show 100*r*r ≤ B by unfold B; omega) (Nat.succ_pos d))
        (Nat.div_le_div_right (Nat.le_succ _))
    · exact shrink (show 100*r*k ≤ B by unfold B; omega) hk
  · exact (Nat.mul_le_mul_right _ (show C (2*k) ≤ B by unfold B; omega)).trans
      (Nat.mul_div_le n B)
  · unfold K at hn; omega

end Papers.Paper01.KimLiu
