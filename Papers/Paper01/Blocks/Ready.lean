module

public import Papers.Paper01.Blocks.GraphTests
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats
open Arrays Shared

universe u

variable {P J : Type*} {X V : Type u} [Fintype P] [Fintype X] [Fintype V]
  {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {q s B B' ζ ζ' : ℝ} {d o : ℕ} {L : Layout P X J} {D : Partition P J q}
  {σ : P ≃ X} {π : P ≃ V} {R : X → V → Prop} {T : Finset (GraphTest X V)}
  {E : ExtraEdges X V} {j k : J} {p r : P} {x y : X} {v : V} {i e : P × X}

variable [Fintype J]

/-- A single pair of bijections, with all graph hypotheses at the position count. -/
structure Ready (D : Partition P J q) (σ : P ≃ X) (π : P ≃ V)
    (G : SimpleGraph X) (F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (R : X → V → Prop) (T : Finset (GraphTest X V)) (E : ExtraEdges X V)
    (d o : ℕ) (s ζ ζ' B B' : ℝ) : Prop extends Chosen D G F B B' R T E σ π where
  large : Real.exp 2 ≤ s
  parameters : GraphParameters s ζ ζ' q
  banned : ForbiddenBounds (Fintype.card P) ζ ζ' R
  z1 : GraphZ1 d (Fintype.card P) s q B B' G F
  z2 : GraphZ2 (Fintype.card P) ζ ζ' G F
  z3 : GraphZ3 o s B B' T
  z4 : GraphZ4 q B B' E

theorem Ready.pos (h : Ready D σ π G F R T E d o s ζ ζ' B B') : 0 < q :=
  (graph_scale h.parameters h.large).1

theorem Ready.small (h : Ready D σ π G F R T E d o s ζ ζ' B B') : q ≤ 1 / 1024 :=
  (graph_scale h.parameters h.large).2.1

theorem Ready.half (h : Ready D σ π G F R T E d o s ζ ζ' B B') : q ≤ 1 / 2 :=
  h.small.trans (by norm_num)

theorem Ready.scale (h : Ready D σ π G F R T E d o s ζ ζ' B B') :
    Scale q (Fintype.card P) :=
  (scale_of_z1 h.z1 h.pos h.half).1

theorem Ready.product (h : Ready D σ π G F R T E d o s ζ ζ' B B') :
    B*B' ≤ 2*Fintype.card P :=
  (scale_of_z1 h.z1 h.pos h.half).2

theorem Ready.room (h : Ready D σ π G F R T E d o s ζ ζ' B B') (j : J) :
    (q^100)⁻¹ ≤ (size (D.layout σ) j : ℝ) ∧ (size (D.layout σ) j : ℝ) ≤ s^3 := by
  have hq := h.pos
  have hs := scale_two h.large
  refine ⟨(inv_anti₀ (pow_pos hq _) (pow_le_pow_of_le_one hq.le
    (h.half.trans (by norm_num)) (by decide : 100 ≤ 200))).trans (D.bounds j).1,
    ((D.bounds j).2.trans h.scale.cap).trans ?_⟩
  have hm : 4 ≤ s^2 := (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hs 2)
  rw [show s^3 = s^2*s from pow_succ s 2]
  exact mul_le_mul hm (inverse_bounds h.parameters h.large).2 (by positivity) (sq_nonneg _)

theorem Ready.count_pos (h : Ready D σ π G F R T E d o s ζ ζ' B B') :
    (0:ℝ) < Fintype.card P := by
  obtain ⟨hl,hr,_⟩ := z1_range h.z1 h.pos h.half
  linarith only [h.product,mul_pos hl hr]

end Papers.Paper01.Blocks
