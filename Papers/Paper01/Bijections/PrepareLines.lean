module

public import Papers.Paper01.Bijections.ChartShape

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

theorem Shape.trim (h : Shape G ε A) (hd : Divided A) (O : I → J → Prop) :
    Shape G ε (A.trim O) := by
  have hs (i j) : markedSet G ε (A.trim O) i j ⊆ markedSet G ε A i j :=
    marked_sub (A' := A.trim O) (A := A) rfl (A.trim_sub O) G ε i j
  refine ⟨h.size,h.cut,?_,h.internal,h.external,?_,?_,?_⟩
  · intro i
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (h.pair_count i)
    exact fun _ hj => mem_line.mpr (hd.trim_occupied.mp (mem_line.mp hj)).1
  · intro j x hx y hy
    exact h.free j (A.trim_sub O j hx) (A.trim_sub O j hy)
  · exact fun i j => (Finset.card_le_card (hs i j)).trans (h.few i j)
  intro i j he
  have hle := Finset.card_le_card (hs i j)
  have hge := h.few i j
  obtain ⟨k,hk⟩ := h.paired i j (by omega)
  exact ⟨k,(hs i j).trans hk⟩

theorem Limits.trim (h : Limits G F ε T A B) (O : I → J → Prop) :
    Limits G F ε T (A.trim O) (B.trim (Function.swap O)) := by
  constructor
  · intro i j
    exact (arcs_mono G (Finset.filter_subset_filter _ (A.trim_sub O j))
      (Finset.Subset.refl _)).trans (h.light i j)
  intro i l hi ht y hy
  exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter
    (Finset.Subset.refl _) (B.trim_sub (Function.swap O) l)))).trans
      (h.across i l hi ht y (B.trim_sub _ _ hy))

theorem Accounts.lines (hc : Accounts A B O) (h : Divided A) (h' : Divided B)
    (hex : Exclusive A B) (hd : Shape G ε A) (hl : Limits G F ε T A B)
    (hs : Separate G F ε A B) :
    Lines G F ε T (A.trim O) (B.trim (Function.swap O)) (cells A B O) := by
  refine ⟨hc.prepare h h' hex,hd.trim h O,hl.trim O,?_⟩
  intro i j hi hj
  exact hs i j (hi.mono (marked_sub (A' := A.trim O) (A := A) rfl (A.trim_sub O) G ε i j))
    (hj.mono (marked_sub (A' := B.trim (Function.swap O)) (A := B) rfl (B.trim_sub (Function.swap O)) F ε j i))

end Papers.Paper01.Table
