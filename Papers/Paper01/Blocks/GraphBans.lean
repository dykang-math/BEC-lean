module

public import Papers.Paper01.Blocks.SupplementBudget
public import Papers.Paper01.Blocks.GraphGain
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


omit [Fintype X] [Fintype J] in
theorem banned_fraction (f : V → Prop) {z : ℝ} {W : Finset V}
    (π : P ≃ V) (hn : (0:ℝ) < Fintype.card P)
    (hb : ((Finset.univ.filter f).card : ℝ) ≤ z^5*Fintype.card P/4)
    (hh : avg W (fun v => flag (f v)) ≤ avg Finset.univ (fun v => flag (f v)) + 4*q^2) :
    ((W.filter f).card : ℝ)/W.card ≤ z^5/4+4*q^2 := by
  rw [avg_flag,avg_flag,Finset.card_univ,← Fintype.card_congr π] at hh
  apply hh.trans
  exact add_le_add ((div_le_iff₀ hn).mpr (by linarith only [hb])) le_rfl

omit [Fintype X] [Fintype V] [Fintype J] in
theorem banned_row (L : Layout P X J) (π : P ≃ V) (R : X → V → Prop) (x : X) :
    (banned L π R ∩ row L x).card ≤
      ((colsAt L π (rowIndex L x)).filter (R x)).card := by
  apply Finset.card_le_card_of_injOn (fun e => π e.1)
  · rintro ⟨p,y⟩ he
    obtain ⟨hb,hr⟩ := Finset.mem_inter.mp he
    have hx : y = x := ((mem_row ..).mp hr).2
    subst y
    obtain ⟨hp,hv⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨column_image hp π,hv⟩
  intro i hi e he hv
  exact Prod.ext (π.injective hv) ((((mem_row ..).mp (Finset.mem_inter.mp hi).2).2).trans
    ((mem_row ..).mp (Finset.mem_inter.mp he).2).2.symm)

omit [Fintype X] [Fintype V] [Fintype J] in
theorem banned_col (L : Layout P X J) (π : P ≃ V) (R : X → V → Prop) (p : P) :
    (banned L π R ∩ col L p).card ≤
      ((rowsAt L (L.slot p)).filter (fun x => R x (π p))).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · rintro ⟨r,y⟩ he
    obtain ⟨hb,hr⟩ := Finset.mem_inter.mp he
    have hp : r = p := ((mem_col ..).mp hr).2
    subst r
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hr).2,(Finset.mem_filter.mp hb).2⟩
  intro i hi e he hv
  exact Prod.ext ((((mem_col ..).mp (Finset.mem_inter.mp hi).2).2).trans
    ((mem_col ..).mp (Finset.mem_inter.mp he).2).2.symm) hv

theorem Ready.a3 (h : Ready D σ π G F R T E d o s ζ ζ' B B') :
    A3 (graphProblem (D.layout σ) π G F R E) ζ ζ' := by
  let L := D.layout σ
  constructor
  · intro x
    apply banned_weight (l := .inl x) h.pos h.small (h.budget (min_le_left ..)).1 _
      (h.supplement_mass _)
    let j := rowIndex L x
    have hx : x ∈ rowsAt L j := (mem_rows ..).mpr rfl
    have hv := banned_fraction (q := q) (W := colsAt L π j) (R x) π h.count_pos
      (h.banned.1 x) (le_of_not_gt fun hb => h.j1 j (Or.inl (Or.inr ⟨x,hx,hb⟩)))
    rw [cols_card] at hv
    rw [mass_of_subset L (Finset.inter_subset_right.trans (line_square L _))]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (banned_row L π R x))
      (size_pos L j).le).trans hv
  intro p
  apply banned_weight (l := .inr p) h.pos h.small (h.budget (min_le_right ..)).1 _
    (h.supplement_mass _)
  let j := D.slot p
  have hp : π p ∈ (D.cell j).image π := Finset.mem_image.mpr ⟨_,cell_self _ _,rfl⟩
  have hv := banned_fraction (q := q) (W := rowsAt L j) (fun x => R x (π p)) σ h.count_pos
    (h.banned.2 (π p)) (le_of_not_gt fun hb => h.j1 j (Or.inr (Or.inr ⟨π p,hp,hb⟩)))
  rw [rows_card] at hv
  rw [mass_of_subset L (Finset.inter_subset_right.trans (line_square L _))]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (banned_col L π R p))
    (size_pos L j).le).trans hv

end Papers.Paper01.Blocks
