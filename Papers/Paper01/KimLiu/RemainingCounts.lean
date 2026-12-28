module

public import Papers.Paper01.KimLiu.TransferPreparation

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Papers.Shared.DenseMatching

/-- Exact proportions on the unused vertices and a solution in the parity case. -/
structure Remaining {W I : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (c : W → Option I) (d t a h N : ℕ) (D U : Finset W) (k : ℕ) : Prop where
  tiles : Tiled G (d+1) k U
  away : Disjoint U D
  room : D.card + U.card ≤ h
  count : ∀ i, (cell c i \ (U ∪ D)).card + k * quota t i = N * quota t i
  clean : ∀ x ∈ cell c none \ (U ∪ D), x ∉ exceptional G c a
  paired : t = 2 → Paired Gᶜ (cell c none \ (U ∪ D))




variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
  (L : Transfers c d t m a N f src dst)

  (b : Booking G c t a src E) (V : Prepared G c d t a h src dst E K D R U k)

omit [Fintype I] in
theorem unused_add (c : W → Option I) (hd : Disjoint U D) (i) :
    (cell c i \ (U ∪ D)).card + (load c U i + load c D i) = (cell c i).card := by
  rw [← load_union c hd,load_eq,Finset.inter_comm]
  exact Finset.card_sdiff_add_card_inter _ _

omit [Fintype I] in
theorem load_univ (c : W → Option I) (i) : load c Finset.univ i = (cell c i).card := by
  rw [load_eq,Finset.univ_inter]

include P F L in
theorem Profile.count_final (he : load c D = f) (hd : Disjoint U D)
    (eq : ∀ i, load c U i + (cell dst i).card = k * quota t i + (cell src i).card) (i) :
    (cell c i \ (U ∪ D)).card + k * quota t i = N * quota t i := by
  have hh := unused_add c hd i
  rw [he] at hh
  have := eq i
  have := P.all_balances F L i
  omega

omit [Fintype I] in
theorem last_after (c : W → Option I) (hT : T ∩ cell c none = {x}) (U D : Finset W) :
    cell c none \ (U ∪ T ∪ D) = (cell c none \ (U ∪ D)).erase x := by
  ext y
  simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_union]
  have hy := Finset.ext_iff.mp hT y
  rw [Finset.mem_inter,Finset.mem_singleton] at hy
  tauto

omit [Fintype I] in
theorem one_last (c : W → Option I) (hx : x ∈ T) (he : c x = none)
    (ht : load c T none = 1) : T ∩ cell c none = {x} := by
  apply Finset.eq_of_subset_of_card_le _ _
  · intro y hy
    have hmem := Finset.mem_inter.mpr ⟨hx,mem_cell.mpr he⟩
    rw [load_eq] at ht
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp ht
    rw [hv] at hy hmem
    exact (Finset.mem_singleton.mp hmem).symm ▸ hy
  rw [load_eq] at ht
  simp [ht]

omit [Fintype J] in
include P V in
theorem Profile.last_room (ht : t = 2) :
    2*m + 2 ≤ (cell c none \ (U ∪ D)).card + 4*h := by
  have hh := P.last_lower
  rw [ht] at hh
  have := V.room
  have := P.room_sizes.1
  have := Finset.le_card_sdiff (U ∪ D) (cell c none)
  have := Finset.card_union_le U D
  omega

include P F L in
theorem Profile.end_counts (V : Prepared G c d t a h src dst E Finset.univ D R U k)
    (he : load c D = f) (i) :
    (cell c i \ (U ∪ D)).card + k * quota t i = N * quota t i := by
  apply P.count_final F L he V.away _ i
  intro j
  simpa only [load_univ] using V.equation j

include P F L in
theorem Profile.pending_odd {u : J}
    (V : Prepared G c d t a h src dst E (Finset.univ.erase u) D R U k)
    (he : load c D = f) (ht : t = 2) (h₁ : src u ≠ none) (h₂ : dst u = none) :
    Odd (cell c none \ (U ∪ D)).card := by
  have hh := unused_add c V.away none
  rw [he] at hh
  have ht' : quota (I := I) t none = 2 := ht
  have ho := P.all_balances F L none
  have hv := V.equation none
  have hm (g : J → Option I) : (cell g none).card =
      load g (Finset.univ.erase u) none + if g u = none then 1 else 0 := by
    rw [← load_univ,← load_insert g (Finset.notMem_erase u Finset.univ) _,Finset.insert_erase
      (Finset.mem_univ u)]
  rw [hm src,hm dst,ht',ite_eq_left h₂,ite_eq_right h₁] at ho
  rw [ht'] at hv
  exact ⟨N-k-1,by omega⟩

end Papers.Paper01.KimLiu
