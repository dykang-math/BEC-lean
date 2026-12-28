module

public import Papers.Paper01.KimLiu.CliqueExchange

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {W : Type} {G : SimpleGraph W} 
  {U S T A B : Finset W} {m z r t k e R n N h : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {Q : Finset (Marked W)} {b' : Marked W} {F : Finset W} {x y : W}

/-- A complete batch of freed centers can be set aside as one clique. -/
theorem close_batch (ht : 0 < t) (hc : T.card ≤ t)
    (hcl : G.IsClique T) (hd : Disjoint (taken Q ∪ A) T)
    (hs : A.card + T.card = k*t)
    (ih : ∀ T' ⊆ T, T'.card < t → ∀ r, A.card + T'.card = r*t →
      Tiled G t (Q.card+r) (taken Q ∪ A ∪ T')) :
    Tiled G t (Q.card+k) (taken Q ∪ A ∪ T) := by
  rcases hc.eq_or_lt with he|he
  · have hp : 0 < k := Nat.pos_of_mul_pos_right (by omega : 0 < k*t)
    have h₀ := ih ∅ (Finset.empty_subset _) ht (k-1)
      (by rw [Finset.card_empty,Nat.sub_mul,one_mul]; omega)
    rw [Finset.union_empty] at h₀
    have hh := h₀.add ht (tiled_single (G.isNClique_iff.mpr ⟨hcl,he⟩)) hd
    rwa [add_assoc,Nat.sub_add_cancel hp] at hh
  exact ih _ (Finset.Subset.refl _) he k hs

/-- Replace one center at a time. The partial clique T of freed centers
    is closed whenever it reaches size t. -/
theorem absorb (ht : 0 < t) (fq : Fleet G B t Q)
    (hr : Compatible G B Q t A.card)
    (hs : A ⊆ B) (hx : Disjoint (taken Q) A)
    (hu : T ⊆ B) (hcl : G.IsClique T) (hl : T.card < t)
    (hd : Disjoint (taken Q ∪ A) T)
    (hc : A.card + T.card = k*t) :
    Tiled G t (Q.card+k) (taken Q ∪ A ∪ T) := by
  induction A using Finset.induction_on generalizing Q T k with
  | empty =>
    rw [Finset.card_empty] at hc
    have hk : k = 0 := by
      by_contra! h
      have := Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero h)
      omega
    subst k
    have he := Finset.card_eq_zero.mp (show T.card = 0 by omega)
    simpa [he] using fq.tiled ht
  | @insert x A hxa ih =>
    rw [Finset.card_insert_of_notMem hxa] at hr hc
    obtain ⟨b,hb⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (Nat.succ_pos _) (hr x (hs (Finset.mem_insert_self _ _)) T hu hl))
    obtain ⟨hb,hf⟩ := Finset.mem_filter.mp hb
    obtain ⟨fq',hd',he⟩ := fq.take hb
    have hb' := fq.ready b hb
    have hc' := Finset.card_erase_add_one hb
    have hsub : b.block ⊆ taken Q := Finset.subset_biUnion_of_mem _ hb
    have hs' : taken (Q.erase b) ⊆ taken Q := by
      exact Finset.subset_union_right.trans he.le
    have hdt := Finset.disjoint_union_left.mp hd
    obtain ⟨h₁,h₂,h₃⟩ := Marked.exchange hb' hf hcl (hdt.1.symm.mono_right hsub)
    have h₄ : b.center ∈ b.block := Finset.mem_insert_self _ _
    have hdc : Disjoint (taken (Q.erase b) ∪ A) (insert b.center T) := by
      apply Finset.disjoint_right.mpr
      intro y hy h
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp hd' h₄)
          fun e => Finset.disjoint_left.mp hx (hsub h₄) (Finset.mem_insert_of_mem e)
      exact Finset.disjoint_right.mp hd hy
        ((Finset.union_subset_union hs' (Finset.subset_insert x A)) h)
    have hrec : Tiled G t ((Q.erase b).card+k)
        (taken (Q.erase b) ∪ A ∪ insert b.center T) := by
      refine close_batch ht (by omega) h₂ hdc (by omega) (fun T' ht' hl r he' => ?_)
      exact ih fq' (hr.erase b) ((Finset.subset_insert _ _).trans hs)
        (hx.mono hs' (Finset.subset_insert _ _))
        (ht'.trans (Finset.insert_subset (hb'.sub h₄) hu))
        (h₂.subset (fun _ hy => ht' hy)) hl (hdc.mono_right ht') he'
    have hdc' : Disjoint (taken (Q.erase b) ∪ A ∪ insert b.center T) (insert x b.rest) := by
      refine Finset.disjoint_right.mpr fun y hy h => ?_
      have h' := hb'.fresh
      have hne : x ∉ taken Q := Finset.disjoint_right.mp hx (Finset.mem_insert_self x A)
      rcases Finset.mem_insert.mp hy with rfl|hy
      · simp only [Finset.mem_union,Finset.mem_insert] at h
        rcases h with (h|h)|(h|h)
        · exact hne (hs' h)
        · contradiction
        · exact hne (h.symm ▸ hsub h₄)
        exact Finset.disjoint_left.mp hdt.2 (Finset.mem_insert_self _ _) h
      have hy' : y ∈ b.block := Finset.mem_insert_of_mem hy
      simp only [Finset.mem_union,Finset.mem_insert] at h
      rcases h with (h|h)|(h|h)
      · exact Finset.disjoint_left.mp hd' hy' h
      · exact Finset.disjoint_left.mp hx (hsub hy') (Finset.mem_insert_of_mem h)
      · exact h' (h ▸ hy)
      exact Finset.disjoint_left.mp hdt.1 (hsub hy') h
    have hdone := hrec.add ht (tiled_single h₁) hdc'
    have heq : taken (Q.erase b) ∪ A ∪ insert b.center T ∪ insert x b.rest =
        taken Q ∪ insert x A ∪ T := by
      rw [← he]
      ext
      simp only [Finset.mem_union,Finset.mem_insert,Marked.block]
      tauto
    rwa [heq,show (Q.erase b).card+k+1 = Q.card+k by omega] at hdone

end Papers.Paper01.KimLiu
