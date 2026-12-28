module

public import Papers.Paper01.Blocks.SparseImages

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


def activeBlocks (D : Partition P J q) (σ : P ≃ X) (π : P ≃ V)
    (G : SimpleGraph X) (F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (E : ExtraEdges X V) (j : J) :=
  insert j (common D σ π (rowTargets G E) (colTargets F E) j)

def conflictSources (D : Partition P J q) (σ : P ≃ X) (π : P ≃ V)
    (G : SimpleGraph X) (F : SimpleGraph V) (E : ExtraEdges X V) (j k : J) :=
  ((edgePairs (rowGraph G E) (across D σ j k) (across D σ j k)) ×ˢ
    (edgePairs (colGraph F E) (across D π j k) (across D π j k))).image
      fun a => (π.symm a.2.1, a.1.1)

theorem Ready.active_link (h : Ready D σ π G F R T E d o s ζ ζ' B B')
    (hk : k ∈ activeBlocks D σ π G F E j) : Linked D (star G T E) σ j k := by
  rcases Finset.mem_insert.mp hk with rfl|hk
  · exact linked_self ..
  obtain ⟨y,hy⟩ := ((mem_reached D).mp (Finset.mem_inter.mp hk).1).2
  obtain ⟨hy,hg⟩ := Finset.mem_inter.mp hy
  obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp hg
  have hl : rowGraph G E ≤ star G T E := le_sup_left
  exact linked_pair D _ σ hx hy (hl ((targets_edges G F h.z4).1 x y he))

theorem Ready.supplement_cover (h : Ready D σ π G F R T E d o s ζ ζ' B B') (j : J) :
    supplement (D.layout σ) π G F E ∩ square (D.layout σ) j ⊆
      (activeBlocks D σ π G F E j).biUnion (conflictSources D σ π G F E j) := by
  rintro ⟨p,x⟩ he
  obtain ⟨hf,hs⟩ := Finset.mem_inter.mp he
  obtain ⟨hp,hx⟩ := Finset.mem_product.mp hs
  obtain ⟨⟨r,y⟩,hi⟩ := (Finset.mem_filter.mp hf).2
  obtain ⟨hm,hr,hw⟩ := (rectangle_iff ..).mp hi
  let k := D.slot r
  have hv : π p ∈ (D.cell j).image π := Finset.mem_image.mpr ⟨_,hp,rfl⟩
  have hv' : π r ∈ (D.cell k).image π := Finset.mem_image.mpr ⟨_,cell_self _ _,rfl⟩
  have hy : y ∈ (D.cell k).image σ :=
    (mem_rows (D.layout σ) _ _).mpr ((mem_entries ..).mp hm)
  have hk : k ∈ activeBlocks D σ π G F E j := by
    rw [activeBlocks,Finset.mem_insert]
    by_cases hn : k = j
    · exact Or.inl hn
    refine Or.inr (Finset.mem_inter.mpr ⟨(mem_reached D).mpr ⟨hn,y,?_⟩,
      (mem_reached D).mpr ⟨hn,π r,?_⟩⟩)
    · exact Finset.mem_inter.mpr ⟨hy,Finset.mem_biUnion.mpr ⟨x,hx,hr⟩⟩
    exact Finset.mem_inter.mpr ⟨hv',Finset.mem_biUnion.mpr ⟨π p,hv,hw⟩⟩
  obtain ⟨hl,hd⟩ := targets_edges G F h.z4
  refine Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image.mpr
    ⟨((x,y),(π p,π r)),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact (mem_edgePairs ..).mpr ⟨⟨Finset.mem_union_left _ hx,Finset.mem_union_right _ hy⟩,
      hl x y hr⟩
  · exact (mem_edgePairs ..).mpr ⟨⟨Finset.mem_union_left _ hv,Finset.mem_union_right _ hv'⟩,
      hd _ _ hw⟩
  simp

theorem Ready.supplement_count (h : Ready D σ π G F R T E d o s ζ ζ' B B') (j : J) :
    ((supplement (D.layout σ) π G F E ∩ square (D.layout σ) j).card : ℝ) ≤
      ((q^10)⁻¹+1)*((q^10)⁻¹*(q^10)⁻¹) := by
  have hq := h.pos
  have hc : ((activeBlocks D σ π G F E j).card : ℝ) ≤ (q^10)⁻¹+1 := by
    apply (Nat.cast_le.mpr (Finset.card_insert_le _ _)).trans
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (h.j6 j) le_rfl
  apply (Nat.cast_le.mpr (Finset.card_le_card (h.supplement_cover j))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  unfold conflictSources
  apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply le_trans (b := ∑ _ ∈ activeBlocks D σ π G F E j, (q^10)⁻¹*(q^10)⁻¹)
  · refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨ha,hb⟩ := h.sparse (h.active_link hk)
    apply (Nat.cast_le.mpr Finset.card_image_le).trans
    rw [Finset.card_product,Nat.cast_mul]
    exact mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
  rw [Finset.sum_const,nsmul_eq_mul]

end Papers.Paper01.Blocks
