module

public import Papers.Paper01.KimLiu.SeedPartition

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V} [DecidableRel H.Adj]
  {R : SimpleGraph I} {X S A P Y U T D : Finset V} {i : I} {x y z u v : V}
  {d m k r h t n : ℕ} {δ e : ℝ} {key : V → V} {f : V → I}

variable {σ τ : V → I}

def earlyColors (Y : Finset V) (key : V → V) (f σ : V → I) (y : V) :=
  if y ∈ Y then σ (key y) else f y

def seedList (H : SimpleGraph V) [DecidableRel H.Adj] (R : SimpleGraph I)
    (A Y : Finset V) (key : V → V) (f σ : V → I) (x : V) :=
  commonIn R ((H.neighborFinset x ∩ (A ∪ Y)).image (earlyColors Y key f σ)) Finset.univ

theorem mem_seedList : i ∈ seedList H R A Y key f σ x ↔
    ∀ y ∈ A ∪ Y, H.Adj x y → R.Adj i (earlyColors Y key f σ y) := by
  simp only [seedList,mem_commonIn,Finset.mem_univ,true_and,Finset.forall_mem_image,
    Finset.mem_inter,SimpleGraph.mem_neighborFinset,and_imp]
  constructor
  · intro h y hy he
    exact h he hy
  · intro h y he hy
    exact h y hy he

variable (s : SeedPartition H S A P Y X key d)
include s

omit [Fintype I] in
theorem SeedPartition.early_a (hx : x ∈ A) :
    earlyColors Y key f σ x = f x :=
  ite_eq_right (Finset.disjoint_left.mp s.disjoint.2 (Finset.mem_union_right _ hx))

theorem SeedPartition.locality (R : SimpleGraph I) (f : V → I)
    (hc : ∀ y ∈ reach H {x} 2, σ y = τ y) :
    seedList H R A Y key f σ x = seedList H R A Y key f τ x := by
  unfold seedList
  suffices he : (H.neighborFinset x ∩ (A ∪ Y)).image (earlyColors Y key f σ) =
      (H.neighborFinset x ∩ (A ∪ Y)).image (earlyColors Y key f τ) by rw [he]
  apply Finset.image_congr
  intro y hy
  by_cases h : y ∈ Y
  · exact (ite_eq_left h).trans ((hc _ (pair_link
      ((H.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1)
      (s.node y h).2.symm)).trans (ite_eq_left h).symm)
  exact (ite_eq_right h).trans (ite_eq_right h).symm

theorem SeedPartition.large (hd : H.maxDegree ≤ d) (hm : ∀ i T, miss R i T ≤ m)
    {B : Finset I} (ht : d*m < B.card) (x : V) :
    (H.neighborFinset x ∩ X).card*m < (B ∩ seedList H R A Y key f σ x).card := by
  let U := H.neighborFinset x ∩ (A ∪ Y)
  have h₁ : (H.neighborFinset x ∩ X).card + U.card ≤ d := by
    have h₀ : Disjoint X (A ∪ Y) :=
      Finset.disjoint_union_right.mpr ⟨s.disjoint.1,s.disjoint.2.mono_left Finset.subset_union_left⟩
    rw [← Finset.card_union_of_disjoint
      (h₀.mono (Finset.inter_subset_right (s₁ := H.neighborFinset x)) Finset.inter_subset_right)]
    exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left)).trans ((H.degree_le_maxDegree _).trans hd)
  have hh := common_lower_uniform R (S := B) (U := U.image (earlyColors Y key f σ))
    (fun i _ => hm i B)
  have h₂ := Nat.mul_le_mul_right m ((Nat.add_le_add_left
    (Finset.card_image_le (s := U) (f := earlyColors Y key f σ)) _).trans h₁)
  rw [add_mul] at h₂
  rw [seedList,common_inter]
  change _ < (commonIn R (U.image (earlyColors Y key f σ)) B).card
  omega

end Papers.Paper01.KimLiu
