module

public import Papers.Paper01.Arrays.SwitchThreshold

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}


/-- The same left and right multiplicities are used at every center.
The two actual side sets may depend on the center. -/
structure Menu (P X : Type*) where
  middle : Finset (P × X)
  left : P × X → Finset (P × X)
  right : P × X → Finset (P × X)
  l : ℕ
  r : ℕ
  left_card : ∀ f ∈ middle, (left f).card = l
  right_card : ∀ f ∈ middle, (right f).card = r

def Menu.atCenter (D : Menu P X) (f : P × X) :=
  ((D.left f) ×ˢ (D.right f)).image (fun x => Switch.mk x.1 f x.2)

def Menu.raw (D : Menu P X) := D.middle.biUnion D.atCenter

def Menu.clean (D : Menu P X) (A : Problem L) (e : P × X) :=
  D.raw.filter (Sound A e)

structure Built (D : Menu P X) (A : Problem L) (M : Finset (P × X)) (j : J)
    (e : P × X) (t ζ ζ' : ℝ) : Prop where
  anchor : e ∈ square L j
  choices : ∀ u ∈ D.raw, Admissible A M j e u
  centers : t * ζ * ζ' * size L j ≤ (D.middle.card : ℝ)
  left : t * ζ ^ 2 * size L j ≤ (D.l : ℝ)
  right : t * ζ' ^ 2 * size L j ≤ (D.r : ℝ)

variable {u : Switch P X} {D : Menu P X}

omit [Fintype P] in
theorem Menu.mem_atCenter :
    u ∈ D.atCenter f ↔ u.mid = f ∧ u.first ∈ D.left f ∧ u.last ∈ D.right f := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact ⟨rfl,Finset.mem_product.mp hv⟩
  rintro ⟨rfl,ha,hb⟩
  exact Finset.mem_image.mpr ⟨(u.first,u.last),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩

omit [Fintype P] in
theorem Menu.mem_raw :
    u ∈ D.raw ↔ u.mid ∈ D.middle ∧
      u.first ∈ D.left u.mid ∧ u.last ∈ D.right u.mid := by
  constructor
  · intro h
    obtain ⟨f,hf,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨rfl,ha,hb⟩ := Menu.mem_atCenter.mp h
    exact ⟨hf,ha,hb⟩
  exact fun h => Finset.mem_biUnion.mpr ⟨u.mid,h.1,Menu.mem_atCenter.mpr ⟨rfl,h.2⟩⟩

omit [Fintype P] in
theorem Menu.raw_card (D : Menu P X) : D.raw.card = D.middle.card * (D.l * D.r) := by
  have hd : (↑D.middle : Set (P × X)).PairwiseDisjoint D.atCenter := by
    intro a _ b _ h
    exact Finset.disjoint_left.mpr (fun u hu hv =>
      h ((Menu.mem_atCenter.mp hu).1.symm.trans (Menu.mem_atCenter.mp hv).1))
  have hh : ∀ f ∈ D.middle, (D.atCenter f).card = D.l * D.r := by
    intro f hf
    unfold Menu.atCenter
    rw [Finset.card_image_of_injective _ (by
      intro a b he
      exact Prod.ext (congrArg Switch.first he) (congrArg Switch.last he))]
    rw [Finset.card_product,D.left_card _ hf,D.right_card _ hf]
  rw [Menu.raw,Finset.card_biUnion hd,Finset.sum_congr rfl hh,Finset.sum_const,smul_eq_mul]

omit [Fintype P] in
theorem uniform_subsets {α β : Type*} (D : Finset α) (U : α → Finset β)
    (r : ℝ) (h : ∀ i ∈ D, r ≤ ((U i).card : ℝ)) :
    ∃ V : α → Finset β, (∀ i, V i ⊆ U i) ∧ ∀ i ∈ D, (V i).card = ⌈r⌉₊ := by
  have hh : ∀ i, ∃ V ⊆ U i, i ∈ D → V.card = ⌈r⌉₊ := by
    intro i
    by_cases hi : i ∈ D
    · obtain ⟨v,hv,hc⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr (h i hi))
      exact ⟨v,hv,fun _ => hc⟩
    exact ⟨U i,Finset.Subset.refl _,fun hi' => (hi hi').elim⟩
  choose V hsub hcard using hh
  exact ⟨V,hsub,hcard⟩

theorem Retained.menu [Fintype X] [Fintype J]
    (h : Retained A (enlarged A T) s ζ ζ' q c₁ c C M)
    (hg : GraphParameters s ζ ζ' q) (hs : SwitchScale c₁ c C t ζ ζ')
    (he : e ∈ square L j) :
    ∃ D : Menu P X, Built D A M j e t ζ ζ' := by
  let U := centers A M ζ ζ' t j e
  obtain ⟨V,hv,hvl⟩ := uniform_subsets U (leftPool A M j e) (t * ζ ^ 2 * size L j)
    (fun _ hf => (mem_centers.mp hf).2.1)
  obtain ⟨W,hw,hwr⟩ := uniform_subsets U (rightPool A M j e) (t * ζ' ^ 2 * size L j)
    (fun _ hf => (mem_centers.mp hf).2.2)
  let D : Menu P X := ⟨U,V,W,_,_,hvl,hwr⟩
  refine ⟨D,he,?_,h.centers_lower hg hs he,Nat.le_ceil _,Nat.le_ceil _⟩
  intro u hu
  obtain ⟨hf,ha,hb⟩ := Menu.mem_raw.mp hu
  exact ⟨center_sub hf,hv _ ha,hw _ hb⟩

end Papers.Paper01.Arrays
