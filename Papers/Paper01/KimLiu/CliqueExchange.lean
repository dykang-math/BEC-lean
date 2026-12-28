module

public import Papers.Paper01.KimLiu.ShortClasses

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- Enough exchange choices for every request even after using some blocks. -/
def Compatible {W : Type} (G : SimpleGraph W) (B : Finset W)
    (Q : Finset (Marked W)) (t k : ℕ) :=
  ∀ v ∈ B, ∀ T ⊆ B, T.card < t → k ≤ (Q.filter fun b => b.Fits G v T).card


variable {W : Type} {G : SimpleGraph W} 
  {U S T A B : Finset W} {m z r t k e R n N h : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {Q : Finset (Marked W)} {b' : Marked W} {D' F : Finset W} {x y : W}

theorem Compatible.erase (h : Compatible G B Q t (k+1)) (b : Marked W) :
    Compatible G B (Q.erase b) t k := by
  intro v hv S hs ht
  have hh := h v hv S hs ht
  rw [Finset.filter_erase]
  by_cases hb : b ∈ Q.filter fun b => b.Fits G v S
  · have := Finset.card_erase_add_one hb
    omega
  rw [Finset.erase_eq_of_notMem hb]
  omega

theorem Fleet.take (h : Fleet G B t Q) (hb : b' ∈ Q) :
    Fleet G B t (Q.erase b') ∧ Disjoint b'.block (taken (Q.erase b')) ∧
      b'.block ∪ taken (Q.erase b') = taken Q := by
  have es := Finset.erase_subset b' Q
  refine ⟨⟨fun i hi => h.ready i (es hi),fun i hi j hj he => h.disjoint (es hi) (es hj) he⟩,
    (Finset.disjoint_biUnion_right _ _ _).mpr (fun b hb' =>
      h.disjoint hb (es hb') (Finset.mem_erase.mp hb').1.symm),?_⟩
  rw [taken,taken,← Finset.biUnion_insert,Finset.insert_erase hb]

theorem Fleet.tiled (h : Fleet G B t Q) (ht : 0 < t) :
    Tiled G t Q.card (taken Q) := by
  obtain ⟨r,rfl⟩ : ∃ r, t = r+1 := ⟨t-1,by omega⟩
  refine ⟨h.size.trans (mul_comm _ _),family_factor (C := fun i : ↥Q => i.val.block)
    (Fintype.card_coe Q) ?_ ?_⟩
  · exact fun i => ⟨Finset.subset_biUnion_of_mem _ i.property,(h.ready _ i.property).clique⟩
  exact fun i j hn => h.disjoint i.property j.property fun he => hn (Subtype.ext he)

theorem Tiled.add (h : Tiled G t k U) (ht : 0 < t) (h' : Tiled G t r T)
    (hd : Disjoint U T) : Tiled G t (k+r) (U ∪ T) := by
  obtain ⟨r,rfl⟩ : ∃ r, t = r+1 := ⟨t-1,by omega⟩
  exact h.join h' hd

theorem Marked.exchange (hb : b'.Ready G t B) (hf : b'.Fits G x T)
    (ht : G.IsClique T) (hd : Disjoint T b'.block) :
    G.IsNClique t (insert x b'.rest) ∧ G.IsClique (insert b'.center T : Finset W) ∧
      (insert b'.center T).card = T.card+1 := by
  have he : x ∉ b'.rest := fun hx => (hf.2 x hx).ne rfl
  have hctr : b'.center ∉ T := Finset.disjoint_right.mp hd (Finset.mem_insert_self _ _)
  have hcl := (G.isNClique_iff.mp hb.clique).1
  have hl : G.IsClique b'.rest :=
    hcl.subset (show (b'.rest : Set W) ⊆ b'.block from fun _ hy =>
      Finset.mem_insert_of_mem hy)
  refine ⟨G.isNClique_iff.mpr ⟨?_,?_⟩,?_,Finset.card_insert_of_notMem hctr⟩
  · rw [Finset.coe_insert]
    exact hl.insert fun y hy _ => hf.2 y hy
  · rw [Finset.card_insert_of_notMem he,← Finset.card_insert_of_notMem hb.fresh]
    exact hb.clique.card_eq
  rw [Finset.coe_insert]
  exact ht.insert fun y hy _ => hf.1 y hy

end Papers.Paper01.KimLiu
