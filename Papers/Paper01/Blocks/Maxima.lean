module

public import Papers.Paper01.Blocks.GainMean
public import Papers.Paper01.Blocks.GraphGain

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


theorem Ready.a5 (h : Ready D σ π G F R T E d o s ζ ζ' B B') :
    A5 (graphProblem (D.layout σ) π G F R E) ζ ζ' := by
  intro j
  let L := D.layout σ
  let A := graphProblem L π G F R E
  obtain ⟨hl,hr,_⟩ := z1_range h.z1 h.pos h.half
  constructor
  · obtain ⟨y,_,hy⟩ := Finset.exists_max_image (rowsAt L j) (t G) (rows_nonempty L j)
    apply gain_mean_le (D.cell j) (slots_nonempty L j) A.colMax
      (fun p => (t F (π p) : ℝ)) h.count_pos h.pos h.small
      (h.budget (min_le_left ..)).2 (Nat.cast_nonneg _) hl.le (t_bound h.z1.1 y)
      hr h.product (h.z2.1 y) (h.col_avg j)
    intro p hp
    apply Finset.sup'_le
    intro x hx
    have he : (p,x) ∈ entries L := (mem_entries L _).mpr ((mem_rows L _ _).mp hx)
    have hh : x ∈ rowsAt L j := by rwa [← (cell_iff D j p).mp hp]
    apply (h.gain he).trans
    exact add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hy x hh)) (Nat.cast_nonneg _))
      (sq_nonneg _)) le_rfl
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image (slots L j) (fun p => t F (π p))
    (slots_nonempty L j)
  rw [← rows_card L j]
  apply gain_mean_le (rowsAt L j) (rows_nonempty L j) A.rowMax
    (fun x => (t G x : ℝ)) h.count_pos h.pos h.small
    (h.budget (min_le_right ..)).2 (Nat.cast_nonneg _) hr.le (t_bound h.z1.2.1 (π p))
    hl (by rw [mul_comm]; exact h.product) (h.z2.2 (π p)) (h.row_avg j)
  intro x hx
  apply Finset.sup'_le
  intro r hr'
  have he : (r,x) ∈ entries L := (mem_entries L _).mpr ((mem_slots L _ _).mp hr').symm
  have hj : rowIndex L x = j := (mem_rows L _ _).mp hx
  have hh : r ∈ slots L j := by rwa [← hj]
  apply (h.gain he).trans
  rw [mul_comm (t F (π p) : ℝ)]
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hp r hh)) (Nat.cast_nonneg _))
    (sq_nonneg _)) le_rfl

end Papers.Paper01.Blocks
