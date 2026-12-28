module

public import Papers.Shared.GraphTheory.RegularChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

variable {V W I : Type} {X Y F : Finset V} {B S T A : Finset W}
  {x y z : V} {v : W} {C D : V → Finset W} {d c : ℕ} {ζ ε p u τ ρ a : ℝ}

variable {G : SimpleGraph W} [DecidableRel G.Adj] {b : ℝ}

variable {H : SimpleGraph V} [DecidableRel H.Adj] {U R : Finset V}

/-- The fixed row family F is not shrunk when one of its rows is used. -/
def visits (H : SimpleGraph V) [DecidableRel H.Adj] (F R : Finset V) :=
  ∑ y ∈ F, (hitsIn H y R:ℝ)

def touched (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (x : V) :=
  X.filter (H.Adj x)

theorem mem_touched : y ∈ touched H X x ↔ y ∈ X ∧ H.Adj x y := Finset.mem_filter

theorem touched_small [Fintype V] (hd : H.maxDegree ≤ d) (X : Finset V) (x : V) :
    (touched H X x).card ≤ d := by
  have hs : touched H X x ⊆ H.neighborFinset x :=
    fun _ h => (H.mem_neighborFinset _ _).mpr (mem_touched.mp h).2
  exact (Finset.card_le_card hs).trans ((H.degree_le_maxDegree _).trans hd)

theorem hits_inserted (hx : x ∉ R) (y : V) :
    hitsIn H y (insert x R) = hitsIn H y R + if H.Adj x y then 1 else 0 := by
  unfold hitsIn
  rw [Finset.filter_insert]
  by_cases h : H.Adj x y
  · rw [ite_eq_left h.symm,ite_eq_left h,Finset.card_insert_of_notMem
      (fun e => hx (Finset.mem_filter.mp e).1)]
  rw [ite_eq_right (fun e => h e.symm),ite_eq_right h,add_zero]

theorem visits_insert (hF : F ⊆ X) (hx : x ∉ R) :
    visits H F (insert x R) = visits H F R + (F ∩ touched H X x).card := by
  have he : F.filter (H.Adj x) = F ∩ touched H X x := by
    ext y
    simp only [Finset.mem_inter,mem_touched,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,hF h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  simp only [visits,hits_inserted hx,Nat.cast_add,Finset.sum_add_distrib]
  congr 1
  rw [← Nat.cast_sum,← Finset.card_filter,he]

theorem visits_le [Fintype V] (hd : H.maxDegree ≤ d) (R F : Finset V) :
    visits H F R ≤ (F.card:ℝ)*d := by
  unfold visits
  exact (Finset.sum_le_sum (s := F) fun y _ =>
    Nat.cast_le (α:=ℝ) |>.mpr (show hitsIn H y R ≤ d from touched_small hd R y)).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul])

end Papers.Shared.Regular
