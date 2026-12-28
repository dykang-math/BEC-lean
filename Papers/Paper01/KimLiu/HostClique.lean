module

public import Papers.Paper01.KimLiu.HostRoom

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

def load {W I : Type} (c : W → Option I) (U : Finset W) (i : Option I) :=
  (U.filter fun y => c y = i).card

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}

omit [Fintype I] in
theorem load_eq (c : W → Option I) (U : Finset W) (i : Option I) :
    load c U i = (U ∩ cell c i).card := by
  rw [cell,Finset.inter_filter,Finset.inter_univ,load]
  congr 2

omit [Fintype W] in
theorem load_sum (c : W → Option I) (U : Finset W) :
    ∑ i, load c U i = U.card := by
  simp only [load,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

omit [Fintype W] [Fintype I] in
theorem load_mono (c : W → Option I) (hs : U ⊆ S) (i) : load c U i ≤ load c S i :=
  Finset.card_le_card (Finset.filter_subset_filter _ hs)

omit [Fintype W] [Fintype I] in
theorem load_insert (c : W → Option I) (hx : x ∉ U) (i) :
    load c (insert x U) i = load c U i + if c x = i then 1 else 0 := by
  unfold load
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem (fun h => hx (Finset.mem_filter.mp h).1)
  · simp

omit [Fintype W] [Fintype I] in
theorem load_pos {i : Option I} (hx : x ∈ S) (h : c x = i) : 0 < load c S i :=
  Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩

omit [Fintype I] in
theorem Safe.grow (hs : Safe G c a U) (he : ∀ x ∈ S, x ∈ exceptional G c a → x ∈ U) :
    Safe G c a S :=
  fun x hx h h' y hy h'' => hs x (he x hx h') h h' y (he y hy h'') h''

variable (P : Profile G c d t m p a h z)
include P

/-- Fill a prescribed vector of multiplicities. Any double primary entry
or oversized last entry must already be supplied by the initial clique. -/
theorem Profile.complete {b : Option I → ℕ}
    (hb : ∑ i, b i ≤ d+1) (ha : A.card ≤ h)
    (hcl : G.IsClique U) (hs : Safe G c a U)
    (hl : ∀ i, load c U i ≤ b i) (hf : ∀ i, b i ≤ quota t i ∨ load c U i = b i) :
    ∃ T : Finset W, U ⊆ T ∧ G.IsClique T ∧
      (∀ x ∈ T, x ∈ U ∨ x ∉ A ∧ x ∉ exceptional G c a) ∧ ∀ i, load c T i = b i := by
  let L := Finset.univ.filter fun T : Finset W => U ⊆ T ∧ G.IsClique T ∧
    (∀ x ∈ T, x ∈ U ∨ x ∉ A ∧ x ∉ exceptional G c a) ∧ ∀ i, load c T i ≤ b i
  have hu : U ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.refl _,
    hcl,fun _ hx => Or.inl hx,hl⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image L Finset.card ⟨U,hu⟩
  obtain ⟨hu',hcl',hnew,ht⟩ := (Finset.mem_filter.mp hT).2
  refine ⟨T,hu',hcl',hnew,fun i => le_antisymm (ht i) (le_of_not_gt fun hlt => ?_)⟩
  have hi := (hf i).resolve_right (fun e =>
    hlt.not_ge (e ▸ load_mono c hu' i))
  have hcard : T.card ≤ d+1 := (load_sum c T).symm.le.trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)).trans hb)
  have hfresh : 2*h < (commonIn G T (cell c i)).card := by
    have hq := hlt.trans_le hi
    cases i with
    | none => exact P.common_last hcard hq
    | some j =>
      have hz : load c T (some j) < 1 := hq
      exact P.common_primary hcard (fun x hx e => hz.not_ge (load_pos hx e))
        (hs.grow fun x hx he => (hnew x hx).resolve_right (fun h => h.2 he))
  obtain ⟨x,hx,hcx,hgood,hadj⟩ := P.fresh ha hfresh
  have hxt : x ∉ T := fun ht => (hadj x ht).ne rfl
  have hn : insert x T ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu'.trans (Finset.subset_insert _ _),
      ?_,?_,?_⟩
    · rw [Finset.coe_insert]
      exact hcl'.insert fun y hy _ => hadj y hy
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact Or.inr ⟨hx,hgood⟩
      exact hnew y hy
    · intro j
      rw [load_insert c hxt,hcx]
      split
      · rename_i he; subst j; exact hlt
      · simpa using ht j
  have hm := hmax _ hn
  rw [Finset.card_insert_of_notMem hxt] at hm
  omega

end Papers.Paper01.KimLiu
