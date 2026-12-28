module

public import Papers.Paper01.KimLiu.HostClique

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}

omit [Fintype W] in
theorem Robust.edge (hr : Robust G m z B) (hs : S ⊆ B) (hm : m ≤ S.card + z) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
  by_contra hc
  apply hr S hs
  refine ⟨hm,fun x hx => ?_⟩
  have he : S.filter (G.Adj x) = ∅ := Finset.eq_empty_of_forall_notMem fun y hy =>
    hc ⟨x,hx,y,(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩
  simp [hitsIn,he]

omit [Fintype W] in
theorem Robust.inherit (hr : Robust G m z B) (hs : S ⊆ B) {m' z' : ℕ}
    (hz : z' ≤ z) (hm : m+z' ≤ m'+z) : Robust G m' z' S := by
  intro U hu h
  exact hr U (hu.trans hs) ⟨by have := h.1; omega, fun x hx => (h.2 x hx).trans hz⟩

variable (P : Profile G c d t m p a h z)
include P

theorem Profile.last_clique (ha : A.card ≤ h) (hk : k ≤ t) :
    ∃ T : Finset W, G.IsNClique k T ∧
      ∀ x ∈ T, c x = none ∧ x ∉ A ∧ x ∉ exceptional G c a := by
  let b (i : Option I) := if i = none then k else 0
  have he : ∑ i, b i = k := by simp [b]
  have hs : Safe G c a ∅ := fun _ hx => (Finset.notMem_empty _ hx).elim
  obtain ⟨T,_,ht,hx,hl⟩ := P.complete (b := b)
    (by rw [he]; have := P.total; omega) ha (by simp) hs
    (by simp [load]) (by rintro (_ | i) <;> simp [b,quota,hk])
  refine ⟨T,G.isNClique_iff.mpr ⟨ht,?_⟩,fun x h => ⟨?_,(hx x h).resolve_left
    (Finset.notMem_empty _)⟩⟩
  · rw [← load_sum c T]
    exact (Finset.sum_congr rfl fun i _ => hl i).trans he
  have hp := load_pos (c := c) h rfl
  rw [hl] at hp
  by_contra hn
  simp [b,hn] at hp

/-- One extra vertex in the last part. After t-1 greedy choices the
common neighborhood is still too large to be independent. -/
theorem Profile.surplus (ha : A.card ≤ h) (ht : 2 ≤ t) :
    ∃ T : Finset W, G.IsNClique (t+1) T ∧
      ∀ x ∈ T, c x = none ∧ x ∉ A ∧ x ∉ exceptional G c a := by
  obtain ⟨T,hcl,hT⟩ := P.last_clique ha (Nat.sub_le t 1)
  obtain ⟨hc,he⟩ := G.isNClique_iff.mp hcl
  let B := cell c none
  let S := commonIn G T B \ (A ∪ exceptional G c a)
  have hs : m ≤ S.card+z := by
    have hl : t*m ≤ B.card+h := P.last_lower
    have h₁ := common_lower_uniform G (U := T) (S := B) (m := m) (fun x _ => P.missing x B)
    have h₂ := Finset.card_sdiff_add_card_inter (commonIn G T B) (A ∪ exceptional G c a)
    have h₃ := (Finset.card_le_card
      (show commonIn G T B ∩ (A ∪ exceptional G c a) ⊆ _ from Finset.inter_subset_right)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ha P.rare))
    have ht' : t*m = T.card*m + m := by
      have : t = T.card+1 := by omega
      rw [this,add_mul,one_mul]
    have := P.scale.chain.2.2.1
    have := P.scale.chain.2.2.2.2.2
    unfold S
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := (P.strong ht).edge (S := S)
    (fun _ hu => (mem_commonIn.mp (Finset.mem_sdiff.mp hu).1).1) hs
  have good (x : W) (hx : x ∈ S) : c x = none ∧ x ∉ A ∧ x ∉ exceptional G c a := by
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hx
    exact ⟨mem_cell.mp (mem_commonIn.mp hin).1,not_or.mp (hout ∘ Finset.mem_union.mpr)⟩
  have ad (x : W) (hx : x ∈ S) : ∀ y ∈ T, G.Adj x y :=
    (mem_commonIn.mp (Finset.mem_sdiff.mp hx).1).2
  have hn (x : W) (hx : x ∈ S) : x ∉ T := fun h => (ad x hx x h).ne rfl
  refine ⟨insert x (insert y T), G.isNClique_iff.mpr ⟨?_,?_⟩,?_⟩
  · rw [Finset.coe_insert,Finset.coe_insert]
    apply (hc.insert fun z hz _ => ad y hy z hz).insert
    intro z hz _
    rcases hz with rfl|hz
    · exact hxy
    exact ad x hx z hz
  · rw [Finset.card_insert_of_notMem (by simp [hxy.ne,hn x hx]),
      Finset.card_insert_of_notMem (hn y hy)]
    omega
  · intro w hw
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl|rfl|hw
    · exact good _ hx
    · exact good _ hy
    exact hT w hw

end Papers.Paper01.KimLiu
