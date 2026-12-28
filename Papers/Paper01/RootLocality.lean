module

public import Papers.Paper01.BlockReplay

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V]
  {q B B' : ℝ} {D : Partition P J q} {K H G : SimpleGraph X} {H' F : SimpleGraph V}
  {j k : J} {σ ρ : P ≃ X} {τ π : P ≃ V} {tests : Finset (GraphTest X V)}
  {extra : ExtraEdges X V} {R : X → V → Prop}

theorem Replay.j1 (h : Replay D K j σ τ ρ π)
    (hf : (σ,τ) ∈ j1Failure (D.cell j) G F B B' q R) :
    (ρ,π) ∈ j1Failure (D.cell j) G F B B' q R := by
  simpa only [j1Failure, sideFailure, Set.mem_union, Set.mem_ofPred_eq, h.rootRows,
    h.rootCols] using hf

theorem Replay.j2 (h : Replay D K j σ τ ρ π)
    (hf : (σ,τ) ∈ j2Failure D K H H' j) : (ρ,π) ∈ j2Failure D K H H' j := by
  obtain ⟨i,hi,hf'⟩ := hf
  refine ⟨i,h.link hi,?_⟩
  simpa only [pairFailure, Set.mem_union, Set.mem_ofPred_eq, Finset.image_union, h.rootRows,
    h.rootCols, h.rows hi, h.cols hi] using hf'

theorem Replay.j3 (h : Replay D K j σ τ ρ π)
    (hf : (σ,τ) ∈ j3Failure (D.cell j) q tests) :
    (ρ,π) ∈ j3Failure (D.cell j) q tests := by
  simpa only [j3Failure, testHits, Set.mem_ofPred_eq, h.rootRows, h.rootCols] using hf

theorem Replay.common_mono (h : Replay D K j σ τ ρ π)
    {L : X → Finset X} {L' : V → Finset V}
    (he : ∀ x y, y ∈ L x → K.Adj x y) :
    common D σ τ L L' j ⊆ common D ρ π L L' j := by
  intro i hi
  simp only [common, Finset.mem_inter, mem_reached] at hi ⊢
  obtain ⟨y,hy⟩ := hi.1.2
  obtain ⟨hy',ht⟩ := Finset.mem_inter.mp hy
  obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp ht
  have hl := linked_pair D K σ hx hy' (he x y hm)
  rw [h.rows hl, h.cols hl, h.rootRows, h.rootCols]
  exact hi

variable [DecidableRel G.Adj] [DecidableRel F.Adj]

theorem Replay.j6 (h : Replay D (star G tests extra) j σ τ ρ π)
    (he : GraphZ4 q B B' extra) (hf : (σ,τ) ∈ j6Failure D G F extra j) :
    (ρ,π) ∈ j6Failure D G F extra j := by
  have ht := (targets_edges G F he).1
  have hs : common D σ τ (rowTargets G extra) (colTargets F extra) j ⊆
      common D ρ π (rowTargets G extra) (colTargets F extra) j :=
    h.common_mono (fun x y hy => (linkGraph_adj _ _ _ _).mpr (.inl (ht x y hy)))
  simp only [j6Failure, Set.mem_ofPred_eq, gt_iff_lt] at hf ⊢
  exact hf.trans_le (Nat.cast_le.mpr (Finset.card_le_card hs))

variable [Fintype J]

theorem Replay.test (h : Replay D K j σ τ ρ π) {t : GraphTest X V}
    (ht : Seen D K σ j (support t)) (hf : τ ∈ testFailure (D.layout σ) F q t) :
    π ∈ testFailure (D.layout ρ) F q t := by
  have hu : Seen D K σ j t.1 := fun x hx => ht x ((mem_support t x).mpr (.inl hx))
  rcases t with ⟨U,Z|z⟩
  · exact h.rect hu hf
  · obtain ⟨v,hv,he⟩ := hf
    have hz := ht z (by simp [support])
    refine ⟨v,?_,h.rect hu he⟩
    change v ∈ (D.cell (D.slot (ρ.symm z))).image π
    rw [h.inverse hz, h.cols ((mem_exposed _ _ _ _ _).mp hz)]
    exact hv

theorem Replay.j45 (h : Replay D (star G tests extra) j σ τ ρ π)
    (hf : τ ∈ blockFailure (D.layout σ) G F q tests j) :
    π ∈ blockFailure (D.layout ρ) G F q tests j := by
  have hg : G ≤ star G tests extra := le_trans (Shared.le_addListedEdges _ _) le_sup_left
  rcases hf with (h₁|h₂)|h₃
  · obtain ⟨t,ht,hm,he⟩ := h₁
    refine .inl (.inl ⟨t,ht,?_,h.test (seen_support ht hm) he⟩)
    change (t.1 ∩ (D.cell j).image ρ).Nonempty
    rw [h.rootRows]
    exact hm
  · obtain ⟨x,hx,v,hv,he⟩ := h₂
    refine .inl (.inr ⟨x,?_,v,?_,h.rect (seen_neighbors hg hx) he⟩)
    · change x ∈ (D.cell j).image ρ
      rw [h.rootRows]
      exact hx
    · change v ∈ (D.cell j).image π
      rw [h.rootCols]
      exact hv
  · obtain ⟨x,hx,v,hv,hl,he⟩ := h₃
    have hu := seen_neighbors hg (D:=D) (σ:=σ) (j:=j) (x:=x) hx
    refine .inr ⟨x,?_,v,?_,h.light hu hl,?_⟩
    · change x ∈ (D.cell j).image ρ
      rw [h.rootRows]
      exact hx
    · change v ∈ (D.cell j).image π
      rw [h.rootCols]
      exact hv
    · rw [h.gain_eq hu]
      exact he

theorem Replay.failure (h : Replay D (star G tests extra) j σ τ ρ π)
    (he : GraphZ4 q B B' extra) (hf : (σ,τ) ∈ rootFailure D G F B B' R tests extra j) :
    (ρ,π) ∈ rootFailure D G F B B' R tests extra j := by
  rcases hf with (((h₁|h₂)|h₃)|h₄₅)|h₆
  · exact .inl (.inl (.inl (.inl (h.j1 h₁))))
  · exact .inl (.inl (.inl (.inr (h.j2 h₂))))
  · exact .inl (.inl (.inr (h.j3 h₃)))
  · exact .inl (.inr (h.j45 h₄₅))
  · exact .inr (h.j6 he h₆)

/-- Each event is constant on the adaptive prescription obtained at the root. -/
def Determined (D : Partition P J q) (K : SimpleGraph X)
    (E : J → Set ((P ≃ X) × (P ≃ V))) : Prop :=
  ∀ j σ τ ρ π, Replay D K j σ τ ρ π → ((σ,τ) ∈ E j ↔ (ρ,π) ∈ E j)

theorem root_local (D : Partition P J q) (G : SimpleGraph X) (F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj] (tests : Finset (GraphTest X V))
    (R : X → V → Prop) (he : GraphZ4 q B B' extra) :
    Determined D (star G tests extra) (rootFailure D G F B B' R tests extra) :=
  fun _ _ _ _ _ h => ⟨h.failure he, h.symm.failure he⟩

end Papers.Paper01.Blocks
