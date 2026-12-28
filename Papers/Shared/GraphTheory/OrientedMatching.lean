module

public import Papers.Shared.GraphTheory.EdgeCounts

@[expose] public section

noncomputable section

namespace Papers.Shared.GraphCounts

open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {U : Finset V} {M N : Finset (V × V)}
  {x y : V} {i : V × V}

def ends (i : V × V) : Finset V := {i.1,i.2}

def used (M : Finset (V × V)) : Finset V := M.biUnion ends

/-- A matching with an arbitrary orientation on each edge. -/
structure Pairs (G : SimpleGraph V) (U : Finset V) (M : Finset (V × V)) : Prop where
  inside : ∀ i ∈ M, i.1 ∈ U ∧ i.2 ∈ U
  edge : ∀ i ∈ M, G.Adj i.1 i.2
  unique : (M : Set (V × V)).PairwiseDisjoint ends

def Covers (G : SimpleGraph V) (U : Finset V) (M : Finset (V × V)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → x ∈ used M ∨ y ∈ used M

theorem mem_used : x ∈ used M ↔ ∃ i ∈ M, x = i.1 ∨ x = i.2 := by
  simp [used,ends]

theorem Pairs.subset (h : Pairs G U M) (hs : N ⊆ M) : Pairs G U N :=
  ⟨fun i hi => h.inside i (hs hi),fun i hi => h.edge i (hs hi),
    fun _ hi _ hj he => h.unique (hs hi) (hs hj) he⟩

theorem Pairs.used_sub (h : Pairs G U M) : used M ⊆ U := by
  intro x hx
  obtain ⟨i,hi,rfl|rfl⟩ := mem_used.mp hx
  · exact (h.inside i hi).1
  exact (h.inside i hi).2

theorem Pairs.used_card (h : Pairs G U M) : (used M).card = 2*M.card := by
  rw [used,Finset.card_biUnion h.unique]
  calc
    _ = ∑ _ ∈ M, 2 := Finset.sum_congr rfl fun i hi => Finset.card_pair (h.edge i hi).ne
    _ = _ := by simp [Nat.mul_comm]

theorem Pairs.insert (h : Pairs G U M) (hx : x ∈ U) (hy : y ∈ U)
    (he : G.Adj x y) (ht : x ∉ used M) (hu : y ∉ used M) :
    Pairs G U (insert (x,y) M) := by
  have hd (i) (hi : i ∈ M) : Disjoint (ends (x,y)) (ends i) := by
    apply Finset.disjoint_left.mpr
    intro v hv hm
    have hn : v ∈ used M := Finset.mem_biUnion.mpr ⟨i,hi,hm⟩
    rcases (show v = x ∨ v = y by simpa [ends] using hv) with rfl|rfl
    · exact ht hn
    exact hu hn
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi'
    · exact ⟨hx,hy⟩
    exact h.inside i hi'
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi'
    · exact he
    exact h.edge i hi'
  intro i hi j hj hn
  rcases Finset.mem_insert.mp hi with he|hi'
  · subst i
    exact hd j ((Finset.mem_insert.mp hj).resolve_left hn.symm)
  rcases Finset.mem_insert.mp hj with he|hj'
  · subst j; exact (hd i hi').symm
  exact h.unique hi' hj' hn

theorem maximal_pairs (G : SimpleGraph V) (U : Finset V) :
    ∃ M, Pairs G U M ∧ Covers G U M := by
  let T := (U ×ˢ U).powerset.filter (Pairs G U)
  have hm {M} (h : Pairs G U M) : M ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun i hi => Finset.mem_product.mpr (h.inside i hi),h⟩
  have hv : Pairs G U ∅ := ⟨by simp,by simp,by simp⟩
  obtain ⟨M,hh,hl⟩ := Finset.exists_max_image T Finset.card ⟨∅,hm hv⟩
  have h : Pairs G U M := (Finset.mem_filter.mp hh).2
  refine ⟨M,h,?_⟩
  intro x hx y hy he
  by_contra! hf
  have hz : (x,y) ∉ M := fun hi => hf.1 (mem_used.mpr ⟨_,hi,Or.inl rfl⟩)
  have hk := hl _ (hm (h.insert hx hy he hf.1 hf.2))
  rw [Finset.card_insert_of_notMem hz] at hk
  exact Nat.not_succ_le_self _ hk

end Papers.Shared.GraphCounts
