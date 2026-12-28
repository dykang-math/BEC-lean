module

public import Papers.Paper01.Blocks.TestImages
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

omit [Fintype P] [Fintype V] [Fintype J] in
theorem degree_cost (hb : (G.maxDegree : ℝ) ≤ B) (x : X) :
    ((G.neighborFinset x).card : ℝ) ≤ B := by
  rw [G.card_neighborFinset_eq_degree]
  exact (Nat.cast_le.mpr (G.degree_le_maxDegree x)).trans hb

theorem Ready.a2 (h : Ready D σ π G F R T E d o s ζ ζ' B B') :
    A2 (D.layout σ) (graphTests (D.layout σ) π F T) q := by
  intro U hu
  obtain ⟨t,ht,Z,hz,rfl⟩ := mem_graphTests.mp hu
  apply (h.test_thin h.pos ht hz).test h.pos (h.half.trans (by norm_num))
  apply (h.test_mass h.pos ht hz).trans
  have hv : (Z.card : ℝ) ≤ 2*B' := by
    rcases t with ⟨A,W|z⟩
    · change Z ∈ ({W} : Finset (Finset V)) at hz
      obtain rfl := Finset.mem_singleton.mp hz
      exact (h.z3.1 _ ht).2
    change Z ∈ (colsAt (D.layout σ) π (D.slot (σ.symm z))).image
      (fun w => F.neighborFinset w) at hz
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
    exact (degree_cost h.z1.2.1 v).trans
      (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans h.z1.2.1) (by norm_num))
  have hc := (div_le_iff₀ h.count_pos).mpr
    (rectangle_product (h.z3.1 _ ht).1 hv h.product)
  linarith only [hc,pow_le_pow_left₀ h.pos.le h.small 2]

theorem Chosen.neighborhood_thin (h : Chosen D G F B B' R T E σ π) (hq : 0 < q)
    (he : e ∈ entries (D.layout σ)) :
    Thin (D.layout σ) π q (G.neighborFinset e.2) (F.neighborFinset (π e.1)) := by
  refine ⟨h.source_light hq e.2,?_⟩
  intro k hk
  obtain ⟨y,hy⟩ := hk
  obtain ⟨hy,hs⟩ := Finset.mem_inter.mp hy
  have hx : e.2 ∈ (D.cell (D.slot e.1)).image σ :=
    (mem_rows (D.layout σ) _ _).mpr ((mem_entries ..).mp he)
  have hv : π e.1 ∈ colsAt (D.layout σ) π (D.slot e.1) :=
    Finset.mem_image.mpr ⟨_,cell_self D _,rfl⟩
  have hu : G ≤ star G T E := (le_addListedEdges G (leftLists E)).trans le_sup_left
  exact h.target_bound (linked_pair D _ σ hx hs (hu ((G.mem_neighborFinset ..).mp hy))) hv

theorem Ready.a4 (h : Ready D σ π G F R T E d o s ζ ζ' B B') :
    A4 (graphProblem (D.layout σ) π G F R E) q := by
  intro e he
  rw [graph_neighbors he]
  have ht := h.neighborhood_thin h.pos he
  refine ⟨?_,ht.square_mass h.pos (h.half.trans (by norm_num))⟩
  rw [← blockMass_entries]
  have hh : ¬ rectangleViolation (D.layout σ) q
      (G.neighborFinset e.2) (F.neighborFinset (π e.1)) π := by
    intro hv
    exact h.j45 (D.slot e.1) (Or.inl (Or.inr ⟨e.2,
      (mem_rows ..).mpr ((mem_entries ..).mp he),π e.1,
      Finset.mem_image.mpr ⟨_,cell_self D _,rfl⟩,hv⟩))
  apply (le_of_not_gt (fun hv => hh ⟨ht.light,hv⟩)).trans
  have hp := mul_le_mul (degree_cost h.z1.1 e.2) (degree_cost h.z1.2.1 (π e.1))
    (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.z1.1)
  have hb := (div_le_iff₀ h.count_pos).mpr (hp.trans h.z1.2.2.2.2.2)
  linarith only [hb,mul_le_mul_of_nonneg_left h.small h.pos.le,h.pos]

end Papers.Paper01.Blocks
