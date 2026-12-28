module

public import Papers.Paper01.KimLiu.CliqueBatch

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- Enough vertices are left at each step, including a possible final
    adjustment. -/
def Budget (d a j h : ℕ) := 2*j+3+2*a + (a+j+1)*(d+1) ≤ h



variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
  (L : Transfers c d t m a N f src dst)

omit [Fintype I] [Fintype J] in
theorem Seed.singleton (hx : c x = none) : Seed G c a none 1 {x} := by
  refine ⟨Finset.singleton_subset_iff.mpr (mem_cell.mpr hx),rfl,?_,?_⟩
  · simp
  intro u hu _ _ v hv _
  exact (Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hu).symm

include P L in
theorem Profile.deletion_budget : Budget d a (Fintype.card J) h := by
  have hs := P.scale.space
  rw [mul_assoc] at hs
  have hd : 1 ≤ d+1 := by omega
  have ha := P.scale.chain.1
  have h₁ := Nat.le_mul_of_pos_left a hd
  have h₂ := Nat.le_mul_of_pos_left ((d+1)*a) hd
  have h₃ := L.length
  have h₄ := Nat.mul_le_mul_left (d+1) h₃
  rw [mul_left_comm] at h₄
  have h₅ := Nat.le_mul_of_pos_right (d+1) ha
  rw [Budget,mul_comm (a+_+1),mul_add,mul_add,mul_one]
  omega

include P F in
theorem Profile.deletions_small (he : load c D = f) : D.card ≤ a := by
  rw [← load_sum c,he]
  exact F.small.trans P.scale.step

include L P F in
theorem Profile.can_reserve (b : Booking G c t a src E) (hr : R.card ≤ 3) :
    (Finset.univ.biUnion E ∪ R).card + ∑ i, f i ≤ h := by
  have := (Finset.card_union_le _ _).trans (Nat.add_le_add b.card hr)
  have hh := P.deletion_budget L
  unfold Budget at hh
  have := F.small.trans P.scale.step
  omega

include P in
theorem Profile.cover_set (hs : S ⊆ cell c none) (hs' : S ⊆ Z)
    (hb : Z.card + S.card*(d+1) ≤ h) :
    ∃ U, Tiled G (d+1) S.card U ∧ S ⊆ U ∧ (∀ x ∈ U, x ∈ S ∨ x ∉ Z) ∧
      ∀ i, load c U i = S.card * quota t i := by
  let E (x : W) : Finset W := {x}
  have he : (S : Set W).PairwiseDisjoint E := by
    intro x _ y _ h
    simp [E,h]
  have hu : S.biUnion E = S := by ext; simp [E]
  have hh := assemble (c := c) (G := G) (b := fun _ => quota t) he
    (hu.le.trans hs') hb (by
      intro j hj A ha
      obtain ⟨T,h₁,h₂,h₃,h₄⟩ := P.balanced (Seed.singleton (mem_cell.mp (hs hj))) P.last ha
      exact ⟨T,h₁,h₂,fun x hx => (h₃ x hx).imp_right And.left,h₄⟩)
  simpa only [hu,Finset.sum_const,smul_eq_mul] using hh

include P L in
theorem Profile.cover_rows (b : Booking G c t a src E) (hs : K.biUnion E ⊆ Z)
    (hb : Z.card + K.card*(d+1) ≤ h) :
    ∃ U, Tiled G (d+1) K.card U ∧ K.biUnion E ⊆ U ∧
      (∀ x ∈ U, x ∈ K.biUnion E ∨ x ∉ Z) ∧
      ∀ i, load c U i + load dst K i = K.card * quota t i + load src K i := by
  obtain ⟨U,hu,he,hnew,hl⟩ := assemble (c := c) (G := G)
    (b := fun j => row t (src j) (dst j)) (fun i _ j _ h =>
      b.disjoint (Set.mem_univ i) (Set.mem_univ j) h) hs hb
    (by
      intro j _ A ha
      obtain ⟨T,h₁,h₂,h₃,h₄⟩ := P.fill_row b j (L.distinct j) ha
      exact ⟨T,h₁,h₂,fun x hx => (h₃ x hx).imp_right And.left,h₄⟩)
  refine ⟨U,hu,he,hnew,fun i => ?_⟩
  have hh := Finset.sum_congr (s₁ := K) rfl fun j _ => P.row_eq (src j) (dst j) i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,Finset.sum_const, smul_eq_mul,
    ← hl,← Finset.sum_filter,← Finset.sum_filter] at hh
  simpa [load] using hh

end Papers.Paper01.KimLiu
