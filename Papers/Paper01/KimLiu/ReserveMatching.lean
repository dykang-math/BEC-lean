module

public import Papers.Paper01.KimLiu.ParityPath
public import Papers.Shared.GraphTheory.ShortMatching

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Papers.Shared.GraphCounts

/-- Delete only the edges joining two exceptional vertices of the last part. -/
def seedGraph {W I : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (c : W → Option I) (a : ℕ) : SimpleGraph W where
  Adj x y := G.Adj x y ∧ Safe G c a {x,y}
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,by rw [Finset.pair_comm]; exact h.2⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

/-- The small cliques used as seeds of the unbalanced copies. -/
structure Seed {W I : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (c : W → Option I) (a : ℕ) (i : Option I) (k : ℕ) (U : Finset W) : Prop where
  sub : U ⊆ cell c i
  size : U.card = k
  clique : G.IsClique U
  safe : Safe G c a U


open Papers.Shared.DenseMatching

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}

variable {X Y : Finset W}

variable {i : Option I}

omit [Fintype I] in
theorem Seed.load_eq (s : Seed G c a i k U) (j : Option I) :
    load c U j = if i = j then k else 0 := by
  by_cases h : i = j
  · rw [ite_eq_left h,← h,KimLiu.load_eq,Finset.inter_eq_left.mpr s.sub,s.size]
  rw [ite_eq_right h,load,Finset.filter_false_of_mem
    (fun x hx he => h ((mem_cell.mp (s.sub hx)).symm.trans he)),Finset.card_empty]

omit [Fintype I] in
theorem seed_adj (hx : x ∈ cell c i) (hy : y ∈ cell c i)
    (he : G.Adj x y) (hs : c x ≠ none ∨ x ∉ exceptional G c a ∨ y ∉ exceptional G c a) :
    (seedGraph G c a).Adj x y := by
  refine ⟨he,fun v hv h hv' w hw hw' => ?_⟩
  have hh := (mem_cell.mp hx).trans (mem_cell.mp hy).symm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> first | rfl | grind

variable (P : Profile G c d t m p a h z)
include P

theorem Profile.seed_neighbors (i : Option I) (x : W) (hx : x ∈ cell c i) :
    ∃ T : Finset W, T ⊆ cell c i ∧ (cell c i).card ≤ T.card + m ∧
      ∀ y ∈ T, (seedGraph G c a).Adj x y := by
  let A := cell c i
  have he := hits_miss G x A
  by_cases e : c x ≠ none ∨ x ∉ exceptional G c a
  · have := P.missing x A
    refine ⟨A.filter (G.Adj x),Finset.filter_subset _ _,?_,fun y hy => ?_⟩
    · change A.card ≤ hitsIn G x A + m
      omega
    obtain ⟨hy,ha⟩ := Finset.mem_filter.mp hy
    exact seed_adj hx hy ha (e.imp_right Or.inl)
  push Not at e
  have ei := (mem_cell.mp hx).symm.trans e.1
  have h' : miss G x A + a ≤ m := by
    dsimp [A]
    rw [ei]
    exact P.exceptional_miss e.2
  let T := A.filter (G.Adj x)
  refine ⟨T \ exceptional G c a,Finset.sdiff_subset.trans (Finset.filter_subset _ _),?_,
    fun y hy => ?_⟩
  · have hh := Finset.le_card_sdiff (exceptional G c a) T
    have := P.rare
    change T.card + _ = A.card at he
    change A.card ≤ _ + m
    omega
  obtain ⟨hy,hb⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hy,ha⟩ := Finset.mem_filter.mp hy
  exact seed_adj hx hy ha (Or.inr (Or.inr hb))

theorem Profile.reserve (hs : 2*k ≤ (cell c i).card)
    (hm : 0 < k → m+k ≤ (cell c i).card) :
    ∃ E : Fin k → Finset W, (∀ j, Seed G c a i 2 (E j)) ∧
      (Set.univ : Set (Fin k)).PairwiseDisjoint E := by
  have hd (x : W) (hx : x ∈ cell c i) : k ≤ hitsIn (seedGraph G c a) x (cell c i) := by
    by_cases h : 0 < k
    · obtain ⟨T,ht,hc,ha⟩ := P.seed_neighbors i x hx
      have := hm h
      exact le_trans (show k ≤ T.card by omega)
        (Finset.card_le_card fun y hy => Finset.mem_filter.mpr ⟨ht hy,ha y hy⟩)
    omega
  obtain ⟨M,hM,hk⟩ := short_matching hs hd
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥M = k from
    (Fintype.card_coe M).trans hk)).symm
  refine ⟨fun j => ends (e j).val,fun j => ?_,fun j _ l _ hn => ?_⟩
  · obtain ⟨h₁,h₂⟩ := hM.inside _ (e j).property
    obtain ⟨ha,hb⟩ := hM.edge _ (e j).property
    refine ⟨?_,Finset.card_pair ha.ne,?_,hb⟩
    · exact Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr h₂)
    simp only [ends,Finset.coe_insert,Finset.coe_singleton]
    exact SimpleGraph.isClique_pair.mpr fun _ => ha
  exact hM.unique (e j).property (e l).property fun he => hn (e.injective (Subtype.ext he))

end Papers.Paper01.KimLiu
