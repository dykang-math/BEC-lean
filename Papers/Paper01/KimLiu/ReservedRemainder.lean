module

public import Papers.Paper01.KimLiu.SecondParity

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Papers.Shared.DenseMatching



variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
  (L : Transfers c d t m a N f src dst)

  (b : Booking G c t a src E) (V : Prepared G c d t a h src dst E K D R U k)

include P F L b in
theorem Profile.no_parity
    (hc : t = 2 → (∀ i, (cell c (some i)).card ≤ m) ∧ ¬ ∃ u v w, Bridge G c a h u v w)
    (hd : Disjoint D (Finset.univ.biUnion E ∪ ∅)) (he : load c D = f) :
    ∃ U k, Remaining G c d t a h N D U k := by
  obtain ⟨U,k,V⟩ := P.prepare F L b (by simp) (by simp) hd he (K := Finset.univ) (by simp)
  have hh : D.card + U.card ≤ h := by have := V.room; omega
  have hg (x) (hx : x ∈ cell c none \ (U ∪ D)) : x ∉ exceptional G c a := by
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
    exact V.clear _ hm (fun h => hn (Finset.mem_union_left _ h))
      (fun h => hn (Finset.mem_union_right _ h)) (by simp)
  refine ⟨U,k,V.tiles,V.away,hh,P.end_counts F L V he,hg,fun ht => ?_⟩
  refine P.no_bridge ht (hc ht).1 (hc ht).2 Finset.sdiff_subset ?_ hg ?_
  · apply le_trans (Finset.card_le_card (t := U ∪ D) ?_)
    · exact (Finset.card_union_le _ _).trans (by omega)
    intro x hx
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
    exact Classical.byContradiction fun h => hn (Finset.mem_sdiff.mpr ⟨hm,h⟩)
  have hq := P.end_counts F L V he none
  rw [quota,ht] at hq
  exact ⟨N-k,by omega⟩

include P F in
/-- Reserve before D is specified. All primary imbalances, exceptional
    last vertices and possible parity obstructions are handled. -/
theorem Profile.arrange :
    ∃ Z : Finset W, Z.card + ∑ i, f i ≤ h ∧
      ∀ D : Finset W, Disjoint D Z → load c D = f →
        ∃ U k, Remaining G c d t a h N D U k := by
  obtain ⟨J,inst,src,dst,L⟩ := P.transfers F
  obtain ⟨E,b⟩ := P.booking L
  by_cases h₁ : t = 2 ∧ ∃ i, m < (cell c (some i)).card
  · obtain ⟨ht,i,hi⟩ := h₁
    obtain ⟨u,hu,hv⟩ := L.parity ht i hi
    exact ⟨_,P.can_reserve F L b (R := ∅) (by simp),
      fun _ => P.first_parity F L b ht (u := u) (by simp [hu]) hv⟩
  by_cases h₂ : t = 2 ∧ ∃ u v w, Bridge G c a h u v w
  · obtain ⟨ht,_,_,_,hr⟩ := h₂
    exact ⟨_,P.can_reserve F L b hr.ends.2,fun _ => P.second_parity F L b ht hr⟩
  have hc (ht : t = 2) : (∀ i, (cell c (some i)).card ≤ m) ∧
      ¬ ∃ u v w, Bridge G c a h u v w :=
    ⟨fun i => le_of_not_gt fun h => h₁ ⟨ht,i,h⟩,fun h => h₂ ⟨ht,h⟩⟩
  exact ⟨_,P.can_reserve F L b (R := ∅) (by simp),fun _ => P.no_parity F L b hc⟩

include P F in
theorem Profile.remainder_size (V : Remaining G c d t a h N D U k) :
    k ≤ N ∧ m ≤ N-k+h ∧
      ∀ i, (cell c i \ (U ∪ D)).card = (N-k)*quota t i := by
  have hs := V.tiles.size
  have hh := V.room
  have hn := P.factor_size F
  have := P.room_sizes
  have hk := Nat.mul_le_mul_left k (show 2 ≤ d+1 by have := P.scale.degree; omega)
  refine ⟨by omega,by omega,fun i => ?_⟩
  rw [Nat.sub_mul]
  have := V.count i
  omega

end Papers.Paper01.KimLiu
