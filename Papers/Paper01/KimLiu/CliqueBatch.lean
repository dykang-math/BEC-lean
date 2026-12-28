module

public import Papers.Paper01.KimLiu.TransferRow

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- A factor with the order equality recorded. -/
structure Tiled {W : Type} (G : SimpleGraph W) (r n : ℕ) (U : Finset W) : Prop where
  size : U.card = n*r
  factor : Factor G U r n



variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}

omit [Fintype W] [DecidableRel G.Adj] in
theorem Tiled.join (b : Tiled G (d+1) k U) (e : Tiled G (d+1) n S)
    (hd : Disjoint U S) : Tiled G (d+1) (k+n) (U ∪ S) := by
  have hc : (U ∪ S).card = (k+n)*(d+1) := by
    rw [Finset.card_union_of_disjoint hd,b.size,e.size,add_mul]
  obtain ⟨Q,hq,hQ,h₁⟩ := b.factor
  obtain ⟨R,hr,hR,h₂⟩ := e.factor
  have h₃ (C) (hC : C ∈ Q) (T) (hT : T ∈ R) : Disjoint C T :=
    hd.mono (hQ _ hC).1 (hR _ hT).1
  have h₄ : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro C h H
    have he := disjoint_self.mp (h₃ C h C H)
    have := (hQ _ h).2.card_eq
    simp [he] at this
  refine ⟨hc,Q ∪ R,by rw [Finset.card_union_of_disjoint h₄,hq,hr],?_,?_⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with h|h
    · exact ⟨(hQ _ h).1.trans Finset.subset_union_left,(hQ _ h).2⟩
    · exact ⟨(hR _ h).1.trans Finset.subset_union_right,(hR _ h).2⟩
  rw [Finset.coe_union]
  exact h₁.union h₂ fun i hi j hj _ => h₃ i hi j hj

omit [Fintype W] [DecidableRel G.Adj] in
theorem tiled_single (h : G.IsNClique r T) : Tiled G r 1 T := by
  refine ⟨by rw [one_mul,h.card_eq],{T},Finset.card_singleton _,?_,?_⟩
  · simpa using h
  simp

omit [Fintype W] [Fintype I] in
theorem load_union (c : W → Option I) (hd : Disjoint U T) (i : Option I) :
    load c (U ∪ T) i = load c U i + load c T i := by
  unfold load
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

omit [Fintype W] [Fintype I] [Fintype J] [DecidableRel G.Adj] in
theorem assemble {b : J → Option I → ℕ} (he : (K : Set J).PairwiseDisjoint E)
    (hs : K.biUnion E ⊆ Z) (hb : Z.card + K.card*(d+1) ≤ h)
    (fill : ∀ j ∈ K, ∀ A : Finset W, A.card ≤ h →
      ∃ T : Finset W, E j ⊆ T ∧ G.IsNClique (d+1) T ∧
        (∀ x ∈ T, x ∈ E j ∨ x ∉ A) ∧ load c T = b j) :
    ∃ U, Tiled G (d+1) K.card U ∧ K.biUnion E ⊆ U ∧
      (∀ x ∈ U, x ∈ K.biUnion E ∨ x ∉ Z) ∧ ∀ i, load c U i = ∑ j ∈ K, b j i := by
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨∅,⟨by simp,∅,rfl,by simp,by simp⟩,by simp,by simp,by simp [load]⟩
  | @insert j K hj ih =>
    rw [Finset.card_insert_of_notMem hj,add_mul,one_mul] at hb
    have hK := Finset.subset_insert j K
    have hj' := Finset.mem_insert_self j K
    rw [Finset.biUnion_insert] at hs
    obtain ⟨U,hu,hsub,hnew,hl⟩ := ih (fun _ hx _ hy hn => he (hK hx) (hK hy) hn)
      (Finset.subset_union_right.trans hs) (by omega) (fun j hj => fill j (hK hj))
    have hcard := hu.size
    obtain ⟨T,ht,hcl,ha,htl⟩ := fill j hj' (Z ∪ U)
      (le_trans (Finset.card_union_le _ _) (by omega))
    have hd : Disjoint (E j) (K.biUnion E) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun i hi =>
        he hj' (hK hi) (by rintro rfl; contradiction)
    have hd' : Disjoint U T := by
      refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      have h := (ha x hx').resolve_right fun h => h (Finset.mem_union_right _ hx)
      exact (hnew x hx).elim (Finset.disjoint_left.mp hd h)
        (fun hh => hh (hs (Finset.mem_union_left _ h)))
    rw [Finset.card_insert_of_notMem hj,Finset.biUnion_insert]
    refine ⟨U ∪ T,hu.join (tiled_single hcl) hd',Finset.union_subset
      (ht.trans Finset.subset_union_right) (hsub.trans Finset.subset_union_left),?_,?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact (hnew _ hx).imp_left (Finset.mem_union_right _)
      exact (ha _ hx).imp (Finset.mem_union_left _) fun h h' => h (Finset.mem_union_left _ h')
    · intro i
      rw [load_union c hd',hl,htl,Finset.sum_insert hj,add_comm]

end Papers.Paper01.KimLiu
