module

public import Papers.Paper01.KimLiu.TransferEdges

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- The multiplicities for a transfer from i to j, balanced when i = j. -/
def row {I : Type} (t : ℕ) (i j k : Option I) :=
  quota t k + (if i = k then 1 else 0) - (if j = k then 1 else 0)




variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
  (L : Transfers c d t m a N f src dst)

include P

theorem Profile.row_eq (i j k : Option I) :
    row t i j k + (if j = k then 1 else 0) = quota t k + (if i = k then 1 else 0) := by
  apply Nat.sub_add_cancel
  have := P.quota_pos k
  split_ifs <;> omega

theorem Profile.row_sum (i j : Option I) : ∑ k, row t i j k = d+1 := by
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ => P.row_eq i j k
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,quota_sum] at hh
  have := P.total
  omega

/-- A clique with the extra multiplicity already supplied can be completed. -/
theorem Profile.finish_source (hne : i ≠ j)
    (hs : Seed G c a i (quota t i + 1) U) (ha : A.card ≤ h) :
    ∃ T : Finset W, U ⊆ T ∧ G.IsNClique (d+1) T ∧
      (∀ x ∈ T, x ∈ U ∨ x ∉ A ∧ x ∉ exceptional G c a) ∧ load c T = row t i j := by
  have hl (k) : load c U k ≤ row t i j k ∧
      (row t i j k ≤ quota t k ∨ load c U k = row t i j k) := by
    rw [hs.load_eq]
    have := P.row_eq i j k
    by_cases hi : i = k
    · subst k
      simp [Ne.symm hne] at this
      simp [this]
    simp [hi] at this ⊢
    omega
  obtain ⟨T,hu,hcl,hnew,he⟩ := P.complete (P.row_sum i j).le ha hs.clique hs.safe
    (fun k => (hl k).1) fun k => (hl k).2
  have hk := funext he
  exact ⟨T,hu,(G.isNClique_iff).mpr ⟨hcl,by rw [← load_sum c,hk,P.row_sum]⟩,hnew,hk⟩

theorem Profile.balanced (hs : Seed G c a none k U)
    (hk : k ≤ t) (ha : A.card ≤ h) :
    ∃ T : Finset W, U ⊆ T ∧ G.IsNClique (d+1) T ∧
      (∀ x ∈ T, x ∈ U ∨ x ∉ A ∧ x ∉ exceptional G c a) ∧ load c T = quota t := by
  have he : ∑ i : Option I, quota t i = d+1 := (quota_sum t).trans P.total
  have hl (i : Option I) : load c U i ≤ quota t i := by
    rw [hs.load_eq]
    cases i <;> simp [quota,hk]
  obtain ⟨T,hu,hcl,hnew,he'⟩ := P.complete he.le ha hs.clique hs.safe hl (fun _ => Or.inl le_rfl)
  have hh := funext he'
  exact ⟨T,hu,G.isNClique_iff.mpr ⟨hcl,by rw [← load_sum c,hh,he]⟩,hnew,hh⟩

omit [Fintype J] in
theorem Profile.fill_row (book : Booking G c t a src E)
    {dst : J → Option I} (u : J) (hne : src u ≠ dst u) (ha : A.card ≤ h) :
    ∃ T : Finset W, E u ⊆ T ∧ G.IsNClique (d+1) T ∧
      (∀ x ∈ T, x ∈ E u ∨ x ∉ A ∧ x ∉ exceptional G c a) ∧
      load c T = row t (src u) (dst u) := by
  by_cases hs : quota t (src u) = 1
  · apply P.finish_source hne _ ha
    rw [hs]
    exact book.seed u hs
  have hi : src u = none := by
    cases e : src u with
    | none => rfl
    | some _ => simp [e,quota] at hs
  rw [book.skip u hs,hi]
  rw [hi] at hs hne
  have ht := P.last
  rw [quota] at hs
  obtain ⟨S,hS,hnew⟩ := P.surplus ha (by omega)
  obtain ⟨hcl,hc⟩ := G.isNClique_iff.mp hS
  have hseed : Seed G c a none (quota (I := I) t none + 1) S :=
    ⟨fun _ hx => mem_cell.mpr (hnew _ hx).1,hc,hcl,
      fun x hx _ he => ((hnew x hx).2.2 he).elim⟩
  obtain ⟨T,_,hcl',hf,hl⟩ := P.finish_source hne hseed ha
  exact ⟨T,Finset.empty_subset _,hcl',fun x hx => Or.inr ((hf x hx).elim
    (fun h => (hnew x h).2) id),hl⟩

end Papers.Paper01.KimLiu
