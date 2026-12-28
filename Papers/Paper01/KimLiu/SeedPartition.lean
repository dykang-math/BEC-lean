module

public import Papers.Paper01.KimLiu.SeedPairs

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V} [DecidableRel H.Adj]
  {R : SimpleGraph I} {X S A P Y U T D : Finset V} {i : I} {x y z u v : V}
  {d m k r h t n : ℕ} {δ e : ℝ} {key : V → V} {f : V → I}

/-- Vertices outside the initial placement with a neighbor in it. -/
def anchors (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :=
  reach H S 1 \ S

/-- The remaining list-homomorphism problem lives on X. -/
structure SeedPartition (H : SimpleGraph V) [DecidableRel H.Adj]
    (S A P Y X : Finset V) (key : V → V) (d : ℕ) : Prop extends Seeds H S P Y key d where
  frontier : A = anchors H S
  rest : X = Finset.univ \ (reach H S 1 ∪ Y)

theorem mem_anchors : x ∈ anchors H S ↔ x ∉ S ∧ ∃ y ∈ S, H.Adj x y := by
  change x ∈ reach H S (0+1) \ S ↔ _
  rw [Finset.mem_sdiff,mem_reach]
  constructor
  · rintro ⟨⟨y,hy,he⟩,hx⟩
    rcases he with rfl|he
    · exact (hx hy).elim
    exact ⟨hx,y,hy,he.symm⟩
  rintro ⟨hx,y,hy,he⟩
  exact ⟨⟨y,hy,Or.inr he.symm⟩,hx⟩

theorem anchors_size (hd : H.maxDegree ≤ d) (S : Finset V) :
    (anchors H S).card ≤ S.card*d := by
  have hh := Finset.card_sdiff_add_card_eq_card
    (show S ⊆ reach H S 1 from reach_mono (r := 0) (by decide : 0 ≤ 1))
  have hc := reach_card hd S 1
  rw [pow_one,mul_add,mul_one] at hc
  unfold anchors
  omega

variable (s : SeedPartition H S A P Y X key d)
include s

theorem SeedPartition.mem_a (hx : x ∈ A) : x ∈ reach H S 1 ∧ x ∉ S := by
  rw [s.frontier] at hx
  exact Finset.mem_sdiff.mp hx

theorem SeedPartition.mem_x : x ∈ X ↔ x ∉ reach H S 1 ∧ x ∉ Y := by
  rw [s.rest]
  simp

theorem SeedPartition.cover : X ∪ A ∪ Y = Finset.univ \ S := by
  have hh : S ⊆ reach H S 1 := reach_mono (r := 0) (by decide : 0 ≤ 1)
  have hy : ∀ y ∈ Y, y ∉ reach H S 1 := fun y h h' => s.far h (reach_step h')
  ext x
  rw [Finset.mem_union,Finset.mem_union,s.mem_x]
  have hs := @hh x
  have ht := hy x
  rw [s.frontier,anchors]
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
  tauto

theorem SeedPartition.disjoint : Disjoint X A ∧ Disjoint (X ∪ A) Y := by
  refine ⟨Finset.disjoint_left.mpr fun x hx ha => (s.mem_x.mp hx).1 (s.mem_a ha).1,
    Finset.disjoint_left.mpr fun x hx hy => ?_⟩
  rcases Finset.mem_union.mp hx with hx|ha
  · exact (s.mem_x.mp hx).2 hy
  exact s.far hy (reach_step (s.mem_a ha).1)

theorem SeedPartition.order :
    Fintype.card V - S.card = X.card + A.card + Y.card := by
  have hh := congrArg Finset.card s.cover
  rw [Finset.card_union_of_disjoint s.disjoint.2,Finset.card_union_of_disjoint s.disjoint.1,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at hh
  exact hh.symm

theorem SeedPartition.centers_sub : P ⊆ X :=
  fun _ hx => s.mem_x.mpr ⟨fun h => s.centers.away _ hx (reach_step (reach_step h)),s.outside hx⟩

theorem SeedPartition.separate (hy : y ∈ Y) (ha : x ∈ A) : ¬ H.Adj x y :=
  fun he => s.far hy (reach_adj (s.mem_a ha).1 he)

end Papers.Paper01.KimLiu
