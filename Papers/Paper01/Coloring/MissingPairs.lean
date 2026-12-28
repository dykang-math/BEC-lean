module

public import Papers.Shared.Probability.GreedyIndependent
public import Papers.Paper01.BlockPairStatistic

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S W : Finset V} {m : ℕ} {K D A : ℝ} {b : ℕ → ℝ}

open Papers.Shared.Draws Blocks

/-- Ordered pairs of distinct vertices joined by an edge of the complement. -/
def gaps (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) :=
  (Z ×ˢ Z).filter fun p => p.2 ∉ zone G p.1

theorem mem_gaps {x y : V} : (x,y) ∈ gaps G W ↔ x ∈ W ∧ y ∈ W ∧ y ∉ zone G x := by
  simp [gaps,and_assoc]

theorem min_holes (G : SimpleGraph V) [DecidableRel G.Adj] (hw : W.Nonempty) :
    ∃ x ∈ W, W.card * (W \ G.neighborFinset x).card ≤ (gaps G W).card + W.card := by
  let f := fun x => W \ zone G x
  obtain ⟨x,hx,hm⟩ := W.exists_min_image (fun x => (f x).card) hw
  have hf : W.card * (f x).card ≤ (gaps G W).card := by
    have hi : ∀ z ∈ gaps G W, z.1 ∈ W :=
      fun z hz => (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) hi,
      ← smul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum (fun y hy => le_trans (hm y hy) ?_)
    exact Finset.card_le_card_of_injOn (fun v => (y,v))
      (fun v hv => Finset.mem_filter.mpr ⟨mem_gaps.mpr ⟨hy,(Finset.mem_sdiff.mp hv).1,
        (Finset.mem_sdiff.mp hv).2⟩,rfl⟩)
      (fun _ _ _ _ h => (Prod.mk.inj h).2)
  have hh : W \ G.neighborFinset x ⊆ insert x (f x) := by
    intro y hy
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hy
    by_cases he : y = x
    · exact Finset.mem_insert.mpr (Or.inl he)
    exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨h,by simp [zone,he,h']⟩)
  refine ⟨x,hx,le_trans (Nat.mul_le_mul_left _
    ((Finset.card_le_card hh).trans (Finset.card_insert_le ..))) ?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_right hf _

/-- Count the pairs lost at the best center. No assumption about vertices
outside W is needed. -/
theorem gaps_lower (G : SimpleGraph V) [DecidableRel G.Adj] (hw : W.Nonempty) :
    ∃ x ∈ W, W.card^2 ≤
      (edgePairs G (W ∩ G.neighborFinset x) (W ∩ G.neighborFinset x)).card +
        3*W.card + 3*(gaps G W).card := by
  obtain ⟨x,hx,hh⟩ := min_holes G hw
  let X := W ∩ G.neighborFinset x
  let Y := W \ G.neighborFinset x
  let E := edgePairs G X X
  have hc : W ×ˢ W ⊆ ((E ∪ gaps G W) ∪ W.diag) ∪ ((W ×ˢ Y) ∪ (Y ×ˢ W)) := by
    rintro ⟨v,w⟩ h
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp h
    by_cases ha : v ∈ G.neighborFinset x
    · by_cases hb : w ∈ G.neighborFinset x
      · refine Finset.mem_union_left _ ?_
        by_cases he : w = v
        · exact Finset.mem_union_right _ (by simp [he,hv])
        refine Finset.mem_union_left _ ?_
        by_cases hg : G.Adj v w
        · exact Finset.mem_union_left _ ((mem_edgePairs ..).mpr
            ⟨⟨Finset.mem_inter.mpr ⟨hv,ha⟩,Finset.mem_inter.mpr ⟨hw,hb⟩⟩,hg⟩)
        exact Finset.mem_union_right _ (mem_gaps.mpr ⟨hv,hw,by simp [mem_zone,he,hg]⟩)
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨hv,Finset.mem_sdiff.mpr ⟨hw,hb⟩⟩))
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hv,ha⟩,hw⟩))
  have hl := (Finset.card_le_card hc).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _)) (Finset.card_union_le ..)))
  rw [Finset.card_product,Finset.diag_card,Finset.card_product,Finset.card_product,
    Nat.mul_comm Y.card] at hl
  refine ⟨x,hx,?_⟩
  change W.card * Y.card ≤ _ at hh
  change W.card^2 ≤ E.card + _ + _
  rw [sq]
  omega

end Papers.Paper01.Coloring
