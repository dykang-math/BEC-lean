module

public import Papers.Paper01.BlockTests
public import Papers.Paper01.BlockAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P J X V : Type*} [Fintype P] [Fintype X] [Fintype V]
  {q : ℝ} (D : Partition P J q) (K : SimpleGraph X)

def Linked (σ : P ≃ X) (j k : J) : Prop :=
  ∃ p ∈ D.cell j, ∃ r ∈ D.cell k, σ r ∈ close K (σ p)

theorem cell_iff (j : J) (p : P) : p ∈ D.cell j ↔ D.slot p = j := by
  simp [Partition.cell]

theorem cell_self (p : P) : p ∈ D.cell (D.slot p) := (cell_iff D _ _).mpr rfl

theorem linked_self (σ : P ≃ X) (j : J) : Linked D K σ j j := by
  obtain ⟨p,hp⟩ := D.onto j
  have hm := (cell_iff D _ _).mpr hp
  exact ⟨p,hm,p,hm,(mem_close K _ _).mpr (.inl rfl)⟩

theorem linked_symm (σ : P ≃ X) {j k : J} (h : Linked D K σ j k) :
    Linked D K σ k j := by
  obtain ⟨p,hp,r,hr,he⟩ := h
  exact ⟨r,hr,p,hp,closed_symm K he⟩

theorem linked_pair (σ : P ≃ X) {j k : J} {x y : X}
    (hx : x ∈ (D.cell j).image σ) (hy : y ∈ (D.cell k).image σ) (he : K.Adj x y) :
    Linked D K σ j k := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨p,hp,r,hr,(mem_close K _ _).mpr (.inr he)⟩

theorem linked_iff (σ : P ≃ X) (j k : J) :
    Linked D K σ j k ↔ ∃ p ∈ D.cell j, ∃ y ∈ close K (σ p), D.slot (σ.symm y) = k := by
  constructor
  · rintro ⟨p,hp,r,hr,he⟩
    exact ⟨p,hp,σ r,he,by rw [σ.symm_apply_apply]; exact (cell_iff D _ _).mp hr⟩
  · rintro ⟨p,hp,y,hy,hk⟩
    exact ⟨p,hp,σ.symm y,(cell_iff D _ _).mpr hk,by rw [σ.apply_symm_apply]; exact hy⟩

/-- All blocks and all positions revealed at the root, including the root itself. -/
def links (σ : P ≃ X) (j : J) :=
  (D.cell j).biUnion fun p => (close K (σ p)).image fun y => D.slot (σ.symm y)

def exposed (σ : P ≃ X) (j : J) := (links D K σ j).biUnion D.cell

theorem mem_links (σ : P ≃ X) (j k : J) : k ∈ links D K σ j ↔ Linked D K σ j k := by
  simp only [links, Finset.mem_biUnion, Finset.mem_image, linked_iff]

theorem mem_exposed (σ : P ≃ X) (j : J) (p : P) :
    p ∈ exposed D K σ j ↔ Linked D K σ j (D.slot p) := by
  simp [exposed, cell_iff, mem_links]

theorem cell_subset_exposed (σ : P ≃ X) (j : J) : D.cell j ⊆ exposed D K σ j := by
  intro p hp
  rw [mem_exposed, (cell_iff D j p).mp hp]
  exact linked_self D K σ j

theorem links_bound (σ : P ≃ X) (j : J) {L : ℝ}
    (hl : ∀ x, ((close K x).card : ℝ) ≤ L) :
    ((links D K σ j).card : ℝ) ≤ (D.cell j).card * L := by
  apply card_biUnion_real
  intro p _
  exact (Nat.cast_le.mpr Finset.card_image_le).trans (hl _)

theorem exposed_bound (σ : P ≃ X) (j : J) {L : ℝ}
    (hl : ∀ x, ((close K x).card : ℝ) ≤ L) :
    ((exposed D K σ j).card : ℝ) ≤ (D.cell j).card * L * blockCap q := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (links_bound D K σ j hl) (Nat.cast_nonneg _))
  exact card_biUnion_real _ _ fun i _ => (D.bounds i).2

/-- Replaying the observed row values determines the complete set of linked indices. -/
theorem links_stable {σ ρ : P ≃ X} {j : J} (h : ρ ∈ prescription (exposed D K σ j) σ) :
    links D K ρ j = links D K σ j := by
  unfold links
  apply Finset.biUnion_congr rfl
  intro p hp
  rw [mem_prescription.mp h p (cell_subset_exposed D K σ j hp)]
  apply Finset.image_congr
  intro y hy
  have hm : σ.symm y ∈ exposed D K σ j :=
    (mem_exposed _ _ _ _ _).mpr ((linked_iff _ _ _ _ _).mpr ⟨p,hp,y,hy,rfl⟩)
  have he : ρ.symm y = σ.symm y := ρ.injective
    (by rw [ρ.apply_symm_apply, mem_prescription.mp h _ hm, σ.apply_symm_apply])
  exact congrArg D.slot he

theorem exposed_stable {σ ρ : P ≃ X} {j : J} (h : ρ ∈ prescription (exposed D K σ j) σ) :
    exposed D K ρ j = exposed D K σ j := by
  rw [exposed, exposed, links_stable D K h]

variable {S T : Finset P}

/-- Find the second index with two observations. There is no global union over indices. -/
theorem linked_union (j : J) {L c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ x, ((close K x).card : ℝ) ≤ L)
    (E : J → Set ((P ≃ X) × (P ≃ V))) (σ : P ≃ X) (τ : P ≃ V)
    (hb : ∀ (k : J) (R : Finset P) (ρ : P ≃ X), R.card ≤ T.card + 2 →
      (given (prescription R ρ ×ˢ prescription S τ)).real (E k) ≤ c) :
    (given (prescription T σ ×ˢ prescription S τ)).real
      {z | ∃ k, Linked D K z.1 j k ∧ z ∈ E k} ≤ (D.cell j).card * (L * c) := by
  let F := fun y : X => {z : (P ≃ X) × (P ≃ V) | z ∈ E (D.slot (z.1.symm y))}
  let H := fun p : P => {z : (P ≃ X) × (P ≃ V) | ∃ y ∈ close K (z.1 p), z ∈ F y}
  have hd := prescription_nonempty S τ
  apply given_union_bound ((prescription_nonempty _ _).product hd) _ (D.cell j) H
  · rintro z ⟨k,hk,he⟩
    obtain ⟨p,hp,y,hy,rfl⟩ := (linked_iff D K _ _ _).mp hk
    exact ⟨p,hp,y,hy,he⟩
  intro p _
  apply given_product_reveal T {p} σ hd
  intro ρ _
  rw [Finset.union_comm, Finset.singleton_union]
  have hm := (prescription_nonempty (insert p T) ρ).product hd
  have hy (y : X) :
      (given (prescription (insert p T) ρ ×ˢ prescription S τ)).real (F y) ≤ c := by
    apply given_product_inverse (insert p T) ρ y hd
    intro θ _
    let r := θ.symm y
    have hn : (insert r (insert p T)).card ≤ T.card + 2 :=
      (Finset.card_insert_le r _).trans (Nat.succ_le_succ (Finset.card_insert_le p _))
    apply le_trans _ (hb (D.slot r) _ θ hn)
    apply given_mono_on ((prescription_nonempty _ _).product hd)
    intro z hz hf
    have he : z.1.symm y = θ.symm y := z.1.injective (by
      rw [Equiv.apply_symm_apply, mem_prescription.mp (Finset.mem_product.mp hz).1 _
        (Finset.mem_insert_self _ _), Equiv.apply_symm_apply])
    change z ∈ E (D.slot (z.1.symm y)) at hf
    rw [he] at hf
    exact hf
  apply le_trans _ (mul_le_mul_of_nonneg_right (hl (ρ p)) hc)
  apply le_trans _ (given_union_bound hm {z | ∃ y ∈ close K (ρ p), z ∈ F y}
    _ F (fun _ he => he) (fun y _ => hy y))
  apply given_mono_on hm
  rintro z hz ⟨y,hy',he⟩
  rw [mem_prescription.mp (Finset.mem_product.mp hz).1 p (Finset.mem_insert_self _ _)] at hy'
  exact ⟨y,hy',he⟩

end Papers.Paper01.Blocks
