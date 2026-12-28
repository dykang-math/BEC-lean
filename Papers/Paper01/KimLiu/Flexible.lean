module

public import Papers.Paper01.References.KimLiu
public import Papers.Shared.GraphTheory.SauerSpencer

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- Non-neighbors include the vertex itself. -/
def Dense {W : Type} [Fintype W] (d n : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj] : Prop :=
  ∀ y, n ≤ G.degree y + (n + 1) / (d + 1)

/-- An embedding as a subgraph, with no condition on nonedges. -/
def Contains {V W : Type} (G : SimpleGraph W) (H : SimpleGraph V) : Prop :=
  ∃ f : V → W, Function.Injective f ∧ ∀ x y, H.Adj x y → G.Adj (f x) (f y)

/-- For maximum degree at most d these cliques are whole components. -/
def rigid {V : Type} [Fintype V] (d : ℕ) (H : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.filter (H.IsNClique (d + 1))

def flex {V : Type} [Fintype V] (d : ℕ) (H : SimpleGraph V) : Finset V :=
  Finset.univ \ (rigid d H).biUnion id

variable {V W : Type} [Fintype V] [Fintype W]
  {H : SimpleGraph V} {G : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel G.Adj]
  {d n : ℕ}

theorem mem_rigid {C : Finset V} : C ∈ rigid d H ↔ H.IsClique C ∧ C.card = d + 1 := by
  simp [rigid, SimpleGraph.isNClique_iff]

omit [DecidableRel H.Adj] in
theorem mem_flex {x : V} : x ∈ flex d H ↔ ∀ C ∈ rigid d H, x ∉ C := by
  simp [flex]

theorem rigid_closed (h : H.maxDegree ≤ d) {C : Finset V} (hc : C ∈ rigid d H)
    {x : V} (hx : x ∈ C) : C = insert x (H.neighborFinset x) := by
  obtain ⟨hcl,hs⟩ := mem_rigid.mp hc
  refine Finset.eq_of_subset_of_card_le (fun y hy => Finset.mem_insert.mpr ?_) ?_
  · by_cases he : y = x
    · exact Or.inl he
    · exact Or.inr ((H.mem_neighborFinset _ _).mpr (hcl hx hy (Ne.symm he)))
  · rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self x),
      SimpleGraph.card_neighborFinset_eq_degree, hs]
    exact Nat.succ_le_succ ((H.degree_le_maxDegree _).trans h)

theorem rigid_disjoint (h : H.maxDegree ≤ d) :
    (↑(rigid d H) : Set (Finset V)).PairwiseDisjoint id := by
  intro C hc D hd hne
  exact Finset.disjoint_left.mpr fun x hxc hxd =>
    hne ((rigid_closed h hc hxc).trans (rigid_closed h hd hxd).symm)

theorem rigid_neighbor (h : H.maxDegree ≤ d) {C : Finset V} (hc : C ∈ rigid d H)
    {x y : V} (hx : x ∈ C) (he : H.Adj x y) : y ∈ C := by
  rw [rigid_closed h hc hx]
  exact Finset.mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr he)

theorem split_order (h : H.maxDegree ≤ d) :
    (d+1) * (rigid d H).card + (flex d H).card = Fintype.card V := by
  have hs : ((rigid d H).biUnion id).card = (d+1) * (rigid d H).card := by
    rw [Finset.card_biUnion (rigid_disjoint h)]
    refine (Finset.sum_congr rfl (g := fun _ => d+1) fun C hc => (mem_rigid.mp hc).2).trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hs, add_comm, flex, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ]

theorem flex_neighbor (h : H.maxDegree ≤ d) {x y : V} (hx : x ∈ flex d H)
    (he : H.Adj x y) : y ∈ flex d H :=
  mem_flex.mpr fun C hc hy => mem_flex.mp hx C hc (rigid_neighbor h hc hy he.symm)

theorem flex_pair (h : H.maxDegree ≤ d) {x : V} (hx : x ∈ flex d H) :
    H.degree x < d ∨ ∃ y z, H.Adj x y ∧ H.Adj x z ∧ y ≠ z ∧ ¬ H.Adj y z := by
  by_cases hd : H.degree x < d
  · exact Or.inl hd
  right
  by_contra hno
  apply mem_flex.mp hx (insert x (H.neighborFinset x)) _ (Finset.mem_insert_self _ _)
  apply mem_rigid.mpr
  constructor
  · intro y hy z hz hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, H.mem_neighborFinset] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact (hne rfl).elim
    · exact hz
    · exact hy.symm
    · exact Classical.byContradiction fun he => hno ⟨y,z,hy,hz,hne,he⟩
  · rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self x),
      SimpleGraph.card_neighborFinset_eq_degree, le_antisymm ((H.degree_le_maxDegree _).trans h)
        (le_of_not_gt hd)]

omit [DecidableRel H.Adj] in
theorem contains_compl_iff (hcard : Fintype.card V = Fintype.card W) (F : SimpleGraph W) :
    Contains Fᶜ H ↔ Packs H F := by
  constructor
  · rintro ⟨f,hf,hadj⟩
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf,hcard⟩), fun x y hxy => ((F.compl_adj _ _).mp (hadj x y hxy)).2⟩
  · rintro ⟨e,he⟩
    exact ⟨e,e.injective,fun x y hxy =>
      (F.compl_adj _ _).mpr ⟨e.injective.ne hxy.ne,he x y hxy⟩⟩

theorem dense_compl (hn : Fintype.card W = n)
    (h : (d+1) * (G.maxDegree+1) ≤ n+1) : Dense d n Gᶜ := by
  intro y
  have hlt := SimpleGraph.degree_lt_card_verts (G := G) y
  have hdiv : G.degree y + 1 ≤ (n+1) / (d+1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr (by
      rw [mul_comm]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (G.degree_le_maxDegree _))) h)
  rw [SimpleGraph.degree_compl]
  omega

end Papers.Paper01.KimLiu
