module

public import Papers.Paper01.Blocks.Ready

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


/-- Two images of the same pair of position blocks. -/
def across (D : Partition P J q) (a : P ≃ X) (j k : J) :=
  (D.cell j).image a ∪ (D.cell k).image a

theorem Chosen.sparse (h : Chosen D G F B B' R T E σ π)
    (hl : Linked D (star G T E) σ j k) :
    ((edgePairs (rowGraph G E) (across D σ j k) (across D σ j k)).card : ℝ) ≤ (q^10)⁻¹ ∧
    ((edgePairs (colGraph F E) (across D π j k) (across D π j k)).card : ℝ) ≤ (q^10)⁻¹ := by
  have hn : (σ,π) ∉ pairFailure (rowGraph G E) (colGraph F E) (D.cell j ∪ D.cell k) q :=
    fun hv => h.j2 j ⟨k,hl,hv⟩
  unfold across
  rw [← Finset.image_union,← Finset.image_union]
  exact ⟨le_of_not_gt (fun hv => hn (Or.inl hv)),le_of_not_gt (fun hv => hn (Or.inr hv))⟩

omit [Fintype P] [Fintype J] [Fintype V] in
theorem adj_count {H : SimpleGraph X} (hh : G ≤ H)
    {U W : Finset X} (hx : x ∈ U) (hw : W ⊆ U) :
    (G.neighborFinset x ∩ W).card ≤ (edgePairs H U U).card := by
  apply Finset.card_le_card_of_injOn (fun y => (x,y))
  · intro y hy
    obtain ⟨hm,hi⟩ := Finset.mem_inter.mp hy
    exact (mem_edgePairs ..).mpr ⟨⟨hx,hw hi⟩,hh ((G.mem_neighborFinset ..).mp hm)⟩
  exact fun _ _ _ _ hv => congrArg Prod.snd hv

theorem Chosen.source_light (h : Chosen D G F B B' R T E σ π) (hq : 0 < q)
    (x : X) : Light (D.layout σ) q (G.neighborFinset x) := by
  intro k
  refine ⟨(D.bounds k).1,?_⟩
  rcases (G.neighborFinset x ∩ rowsAt (D.layout σ) k).eq_empty_or_nonempty with hz|hz
  · rw [hz,Finset.card_empty,Nat.cast_zero]; positivity
  obtain ⟨y,hy⟩ := hz
  obtain ⟨hy,hk⟩ := Finset.mem_inter.mp hy
  have hx : x ∈ (D.cell (D.slot (σ.symm x))).image σ :=
    Finset.mem_image.mpr ⟨_,cell_self _ _,σ.apply_symm_apply x⟩
  have hu : G ≤ rowGraph G E := le_addListedEdges _ _
  have hw : rowGraph G E ≤ star G T E := le_sup_left
  have hl := linked_pair D _ σ hx (show y ∈ (D.cell k).image σ from hk)
    (hw (hu ((G.mem_neighborFinset ..).mp hy)))
  apply le_trans _ (h.sparse hl).1
  exact Nat.cast_le.mpr (adj_count hu (Finset.mem_union_left _ hx) Finset.subset_union_right)

theorem Chosen.target_bound (h : Chosen D G F B B' R T E σ π)
    (hl : Linked D (star G T E) σ j k) (hv : v ∈ colsAt (D.layout σ) π j) :
    ((F.neighborFinset v ∩ colsAt (D.layout σ) π k).card : ℝ) ≤ (q^10)⁻¹ := by
  apply le_trans _ (h.sparse hl).2
  exact Nat.cast_le.mpr (adj_count (le_addListedEdges F (rightLists E))
    (Finset.mem_union_left _ hv) Finset.subset_union_right)

end Papers.Paper01.Blocks
