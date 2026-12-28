module

public import Papers.Paper01.Blocks.GraphMass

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


theorem Ready.budget (h : Ready D σ π G F R T E d o s ζ ζ' B B') {z : ℝ}
    (hz : min ζ ζ' ≤ z) : q ≤ z^5 ∧ q ≤ z := by
  have hm := (lt_min h.parameters.1 h.parameters.2.2.1).le
  have hp := h.parameters.2.2.2.2.1.le.trans (pow_le_pow_left₀ hm hz 5)
  refine ⟨hp,?_⟩
  rcases le_total z 1 with hv|hv
  · exact hp.trans (pow_le_of_le_one (hm.trans hz) hv (by decide))
  exact (h.half.trans (by norm_num : (1:ℝ)/2 ≤ 1)).trans hv

theorem Ready.gain (h : Ready D σ π G F R T E d o s ζ ζ' B B')
    (he : e ∈ entries (D.layout σ)) :
    (graphProblem (D.layout σ) π G F R E).gain e ≤
      (t G e.2 : ℝ)*t F (π e.1)/(Fintype.card P : ℝ)^2 + 7*q^2 := by
  rw [graph_gain he]
  exact le_of_not_gt fun hb => h.j45 (D.slot e.1) (Or.inr ⟨e.2,
    (mem_rows ..).mpr ((mem_entries ..).mp he),π e.1,
    Finset.mem_image.mpr ⟨_,cell_self D _,rfl⟩,h.source_light h.pos _,hb⟩)

theorem Ready.col_avg (h : Ready D σ π G F R T E d o s ζ ζ' B B') (j : J) :
    avg (D.cell j) (fun p => (t F (π p) : ℝ) / B'^2) ≤ averageT F / B'^2 + 4*q^2 := by
  have he : avg ((D.cell j).image π) (normalizedT F B') ≤
      avg Finset.univ (normalizedT F B') + 4*q^2 :=
    le_of_not_gt fun hb => h.j1 j (Or.inl (Or.inl hb))
  rw [avg_normalizedT, avg, Finset.sum_image (fun _ _ _ _ hv => π.injective hv),
    Finset.card_image_of_injective _ π.injective] at he
  exact he

theorem Ready.row_avg (h : Ready D σ π G F R T E d o s ζ ζ' B B') (j : J) :
    avg (rowsAt (D.layout σ) j) (fun x => (t G x : ℝ) / B^2) ≤
      averageT G / B^2 + 4*q^2 := by
  rw [← avg_normalizedT G B]
  exact le_of_not_gt fun hb => h.j1 j (Or.inr (Or.inl hb))

end Papers.Paper01.Blocks
