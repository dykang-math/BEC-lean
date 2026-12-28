module

public import Papers.Paper01.Many.JointScale
public import Papers.Paper01.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Table Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

variable {T : V → Finset (Finset V)} {X : Finset V}
  {b : ↥g.Z → Finset f.Node} {O : ↥f.Z → ↥g.Z → Prop} {v : ↥f.Z → ℕ}

theorem Scene.two_width (h : Scene k n ε β α ξ f g) : 2*(k:ℝ) ≤ (k:ℝ)^2 := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (le_trans (by decide : 2 ≤ 64) h.range.count)) (Nat.cast_nonneg _)

theorem Scene.z1_left (h : Scene k n ε β α ξ f g) :
    (ξ^25)^(-(1000:ℝ)) ≤ jointCap ξ g :=
  h.range.cap_floor.trans ((mul_le_mul_of_nonneg_left h.real_width
    (pow_pos h.range.beta 8).le).trans h.cap_lo)

theorem Scene.z1_product (h : Scene k n ε β α ξ f g) :
    jointCap ξ g * width F ≤ (1+ξ^25/4)*Fintype.card g.Node := by
  rw [joint_product]
  exact mul_le_mul_of_nonneg_right (by linarith only [pow_pos h.range.xi 25])
    (Nat.cast_nonneg _)

theorem Grid.forward_z1 (m : Grid k n ε β α ξ f g T b X O v)
    (hk : k = D G) :
    GraphZ1 2 (Fintype.card g.Node) k (ξ^25) (jointCap ξ g) (width F)
      (joint G X v) g.graph := by
  have he : width G = k := congrArg Nat.cast hk.symm
  exact ⟨m.joint_max,m.scene.right_max,m.scene.z1_left,
    m.scene.range.floor_le.trans m.scene.real_width',
    m.scene.cap_hi.trans (by rw [he]; exact m.scene.two_width),m.scene.z1_product⟩

theorem Grid.reverse_z1 (m : Grid k n ε β α ξ f g T b X O v)
    (hk : k = D F) :
    GraphZ1 2 (Fintype.card g.Node) k (ξ^25) (width F) (jointCap ξ g)
      g.graph (joint G X v) := by
  have he : width F = k := congrArg Nat.cast hk.symm
  exact ⟨m.scene.right_max,m.joint_max,m.scene.range.floor_le.trans m.scene.real_width',
    m.scene.z1_left,by linarith only [m.scene.two_width,he,width_pos F],
    (mul_comm ..).le.trans m.scene.z1_product⟩

theorem adjusted_triangles {q d z : ℝ} (hq : 0 ≤ q) (hd : q ≤ d) (hu : d ≤ 1)
    (hz : z ≤ d/2) : (1+q/100)^2*(1-d) ≤ 1-z := by
  have he : (1+q/100)^2 ≤ 1+q/2 := by
    linarith only [hq,mul_le_of_le_one_left hq (hd.trans hu)]
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hu),hd,hz,
    mul_nonneg hq (hq.trans hd)]

theorem Scene.multiply_triangles (h : Scene k n ε β α ξ f g)
    {d z : ℝ} (hd : ξ^25 ≤ d) (hu : d ≤ 1) (hz : z ≤ d/2) :
    jointCap ξ g ^ 2 * ((1-d)*width F^2) ≤ (1-z)*(Fintype.card g.Node:ℝ)^2 := by
  rw [mul_left_comm,← mul_pow,joint_product,mul_pow,← mul_assoc,mul_comm (1-d)]
  exact mul_le_mul_of_nonneg_right (adjusted_triangles (pow_pos h.range.xi _).le hd hu hz)
    (sq_nonneg _)

theorem Grid.triangles (m : Grid k n ε β α ξ f g T b X O v) :
    GraphZ2 (Fintype.card g.Node) (β^8/2) (ξ^5) (joint G X v) g.graph := by
  have h := m.scene
  have hx : ξ^25 ≤ ξ^5 := pow_le_pow_of_le_one h.range.xi.le h.range.xi_one (by decide)
  have hy : ξ^5 ≤ ξ^4/4 := by
    linarith only [mul_le_mul_of_nonneg_left h.range.xi_small (pow_pos h.range.xi 4).le,
      pow_pos h.range.xi 4]
  have hm := pow_le_pow_left₀ (Nat.cast_nonneg _) m.joint_max 2
  constructor
  · intro x
    have ht := (Nat.cast_le (α := ℝ)).mpr (t_le_maxDegree_sq (joint G X v) x)
    rw [Nat.cast_pow] at ht
    exact (mul_le_mul (ht.trans hm) h.unit_average (averageT_nonneg _) (sq_nonneg _)).trans
      (h.multiply_triangles (by linarith only [hx,h.range.zeta,pow_pos h.range.beta 8])
        (pow_le_one₀ h.range.beta.le h.range.beta_one) le_rfl)
  intro y
  rw [mul_comm]
  have he := (h.right.unit_bounds h.range.scale_right).edges y
  apply (mul_le_mul ((averageT_le_maxDegree_sq _).trans hm) he (Nat.cast_nonneg _)
    (sq_nonneg _)).trans
  exact h.multiply_triangles (by linarith only [hx,hy,pow_pos h.range.xi 4])
    (by linarith only [pow_le_one₀ h.range.xi.le h.range.xi_one (n := 4)])
    (by linarith only [hy])

end Papers.Paper01.Many
