module

public import Papers.Paper01.Statements
public import Papers.Paper01.ObstructionBounds

@[expose] public section

namespace Papers.Paper01

open Papers.Shared

variable {dStar n : ℕ}

section

variable {V W : Type*} [Fintype V] [Fintype W]
  {H : SimpleGraph V} {F : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel F.Adj]

theorem StabilityS1.product_le (h1 : StabilityS1 H F n) (hd : 1 ≤ d H F) :
    d H F * b H F ≤ n := by
  have hp : (d H F : ℝ) * b H F ≤ n :=
    le_trans h1 (mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ (delta_pos hd).le))
  exact_mod_cast hp

theorem ObstructionWitness.not_s1 (w : ObstructionWitness n H F) (hd : 1 ≤ d H F) :
    ¬ StabilityS1 H F n :=
  (w.product_lower hd).not_ge

theorem ObstructionWitness.not_s2 (w : ObstructionWitness n H F)
    (hV : Fintype.card V = n) (hd : 1 ≤ d H F) : ¬ StabilityS2 H F n :=
  fun h2 => (w.card_lowVertices_lt hV hd).not_ge h2.2.1

theorem ObstructionWitness.not_s3 (w : ObstructionWitness n H F)
    (hV : Fintype.card V = n) (hW : Fintype.card W = n) (hd : 1 ≤ d H F) :
    ¬ StabilityS3 H F n := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := w.exists_notMem_both hV hd
  intro h3
  rcases h3.2 with h | h
  · rw [(Finset.card_eq_iff_eq_univ _).mp (h.trans hV.symm)] at hx
    exact hx (Finset.mem_univ x)
  · rw [(Finset.card_eq_iff_eq_univ _).mp (h.trans hW.symm)] at hy
    exact hy (Finset.mem_univ y)

end

section

variable {V W : Type} [Fintype V] [Fintype W]
  {H : SimpleGraph V} {F : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel F.Adj]

/-- Section 11.2: one orientation works simultaneously for all thresholds. -/
theorem lowVertices_weight_of_obstructionAt (hd : 0 < dStar) (h : ObstructionAt dStar)
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hd' : dStar ≤ d H F) (hp : d H F * b H F ≤ n) (hnp : ¬ Packs H F) :
    (∀ η : ℝ, η * (lowVertices H η).card < delta (d H F) ^ 2 * n) ∨
    (∀ η : ℝ, η * (lowVertices F η).card < delta (d H F) ^ 2 * n) := by
  have hpos : 1 ≤ d H F := hd.trans_le hd'
  rcases h n V W hV hW H F hd' hp hnp with w | w
  · exact Or.inl (w.lowVertices_weight_lt hV hpos)
  · right
    rw [delta_d_comm H F]
    exact w.lowVertices_weight_lt hW (hpos.trans_eq (d_comm H F))

theorem packs_of_s1 (hd : 0 < dStar) (h : ObstructionAt dStar)
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hd' : dStar ≤ d H F) (h1 : StabilityS1 H F n) : Packs H F := by
  have hpos : 1 ≤ d H F := hd.trans_le hd'
  by_contra hnp
  rcases h n V W hV hW H F hd' (h1.product_le hpos) hnp with w | w
  · exact w.not_s1 hpos h1
  · exact w.not_s1 (hpos.trans_eq (d_comm H F)) ((stabilityS1_comm H F n).mp h1)

theorem packs_of_s2 (hd : 0 < dStar) (h : ObstructionAt dStar)
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hd' : dStar ≤ d H F) (h2 : StabilityS2 H F n) : Packs H F := by
  have hpos : 1 ≤ d H F := hd.trans_le hd'
  by_contra hnp
  rcases h n V W hV hW H F hd' h2.1 hnp with w | w
  · exact w.not_s2 hV hpos h2
  · exact w.not_s2 hW (hpos.trans_eq (d_comm H F)) ((stabilityS2_comm H F n).mp h2)

theorem packs_of_s3 (hd : 0 < dStar) (h : ObstructionAt dStar)
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hd' : dStar ≤ d H F) (h3 : StabilityS3 H F n) : Packs H F := by
  have hpos : 1 ≤ d H F := hd.trans_le hd'
  by_contra hnp
  rcases h n V W hV hW H F hd' h3.1 hnp with w | w
  · exact w.not_s3 hV hW hpos h3
  · exact w.not_s3 hW hV (hpos.trans_eq (d_comm H F)) ((stabilityS3_comm H F n).mp h3)

end

theorem stabilityAt_of_obstructionAt {dStar : ℕ}
    (hd : 0 < dStar) (h : ObstructionAt dStar) : StabilityAt dStar := by
  intro n V W _ _ hV hW H F _ _ hd' δ hs
  change StabilityS1 H F n ∨ StabilityS2 H F n ∨ StabilityS3 H F n at hs
  rcases hs with h1 | h2 | h3
  · exact packs_of_s1 hd h hV hW hd' h1
  · exact packs_of_s2 hd h hV hW hd' h2
  · exact packs_of_s3 hd h hV hW hd' h3

theorem theorem12_of_lemma31 (h : Lemma31) : Theorem12 := by
  obtain ⟨dStar, hd, hobs⟩ := h
  exact ⟨dStar, hd, stabilityAt_of_obstructionAt hd hobs⟩

/-- The triangle-free consequence in the introduction, with the same degree threshold. -/
def TriangleFreeAt (dStar : ℕ) : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
      dStar ≤ d H F → d H F * b H F ≤ n → H.CliqueFree 3 ∨ F.CliqueFree 3 → Packs H F

theorem triangleFreeAt_of_stabilityAt (hd : 0 < dStar) (hs : StabilityAt dStar) :
    TriangleFreeAt dStar := by
  intro n V W _ _ hV hW H F _ _ hd' hp ht
  have hδ := delta_d_mem H F (hd.trans_le hd')
  apply hs n V W hV hW H F hd'
  refine Or.inr (Or.inr ⟨hp, ?_⟩)
  rcases ht with ht | ht
  · left
    rw [lowVertices_eq_univ_of_triangleFree H ht hδ, Finset.card_univ, hV]
  · right
    rw [lowVertices_eq_univ_of_triangleFree F ht hδ, Finset.card_univ, hW]

theorem triangleFree_of_theorem12 (h : Theorem12) :
    ∃ dStar : ℕ, 0 < dStar ∧ StabilityAt dStar ∧ TriangleFreeAt dStar := by
  obtain ⟨dStar, hd, hs⟩ := h
  exact ⟨dStar, hd, hs, triangleFreeAt_of_stabilityAt hd hs⟩

theorem triangleFree_of_lemma31 (h : Lemma31) :
    ∃ dStar : ℕ, 0 < dStar ∧ ObstructionAt dStar ∧ StabilityAt dStar ∧ TriangleFreeAt dStar := by
  obtain ⟨dStar, hd, ho⟩ := h
  have hs := stabilityAt_of_obstructionAt hd ho
  exact ⟨dStar, hd, ho, hs, triangleFreeAt_of_stabilityAt hd hs⟩

end Papers.Paper01
