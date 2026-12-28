module

public import Papers.Paper01.Basic

@[expose] public section

namespace Papers.Paper01

variable {V W : Type*} [Fintype V] [Fintype W] (H : SimpleGraph V) (F : SimpleGraph W)
  [DecidableRel H.Adj] [DecidableRel F.Adj]

theorem d_comm : d H F = d F H := min_comm _ _

theorem b_comm : b H F = b F H := max_comm _ _

theorem d_le_b : d H F ≤ b H F := min_le_max

theorem d_mul_b : d H F * b H F = H.maxDegree * F.maxDegree :=
  min_mul_max _ _

theorem maxDegree_sq_mul_eq :
    (H.maxDegree : ℝ) ^ 2 * (F.maxDegree : ℝ) ^ 2 = ((d H F : ℝ) * b H F) ^ 2 := by
  rw [← mul_pow, ← Nat.cast_mul, ← Nat.cast_mul, d_mul_b]

theorem delta_d_comm : delta (d H F) = delta (d F H) := congrArg delta (d_comm H F)

theorem maxDegrees_pos (hd : 1 ≤ d H F) : 0 < H.maxDegree ∧ 0 < F.maxDegree :=
  le_min_iff.mp hd

theorem order_pos_of_d_mul_b_le {n : ℕ} (hd : 1 ≤ d H F) (hp : d H F * b H F ≤ n) :
    0 < n :=
  lt_of_lt_of_le (Nat.mul_pos hd (hd.trans (d_le_b H F))) hp

theorem delta_d_mem (hd : 1 ≤ d H F) : delta (d H F) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨delta_pos hd, delta_le_one hd⟩

theorem delta_sq_le {k : ℕ} (hk : 1 ≤ k) : delta k ^ 2 ≤ delta k :=
  sq_le (delta_pos hk).le (delta_le_one hk)

/-- These three conditions unfold to the three alternatives in StabilityAt. -/
def StabilityS1 (n : ℕ) : Prop :=
  (d H F : ℝ) * b H F ≤ (1 - delta (d H F)) * n

def StabilityS2 (n : ℕ) : Prop :=
  let δ := delta (d H F)
  d H F * b H F ≤ n ∧
    δ * n ≤ ((lowVertices H δ).card : ℝ) ∧ δ * n ≤ ((lowVertices F δ).card : ℝ)

def StabilityS3 (n : ℕ) : Prop :=
  let δ := delta (d H F)
  d H F * b H F ≤ n ∧ ((lowVertices H δ).card = n ∨ (lowVertices F δ).card = n)

theorem stabilityS1_comm (n : ℕ) : StabilityS1 H F n ↔ StabilityS1 F H n := by
  unfold StabilityS1
  rw [d_comm H F, b_comm H F]

theorem stabilityS2_comm (n : ℕ) : StabilityS2 H F n ↔ StabilityS2 F H n := by
  unfold StabilityS2
  rw [d_comm H F, b_comm H F]
  exact and_congr_right' and_comm

theorem stabilityS3_comm (n : ℕ) : StabilityS3 H F n ↔ StabilityS3 F H n := by
  unfold StabilityS3
  rw [d_comm H F, b_comm H F]
  exact and_congr_right' or_comm

end Papers.Paper01
