module

public import Papers.Paper01.Arrays.NeighborhoodSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Rounds Shared.FiniteWeights Shared.Coins

variable {P X J : Type*} [Fintype P] {L : Layout P X J} {A : Problem L}
  {T : Finset (Finset (P × X))} {S : Finset (P × X)}
  {s q ζ ζ' : ℝ} {d o : ℕ} {w : P × X → ℝ} {e i k : P × X} {l : X ⊕ P}
  {p : Bias (P × X)} {u : P × X → ℝ} {r : ℕ}

attribute [local instance] entryOrder

open Shared MeasureTheory

variable [Fintype X] [Fintype J]

def owners (L : Layout P X J) (T : Finset (Finset (P × X))) (i : P × X) :=
  Finset.univ.filter fun z : Anchor P X J T => i ∈ core L T z

theorem A1.owners_card (h₁ : A1 L T d o s q) (h₂ : A2 L T q)
    (hs : 10 ≤ s) (i : P × X) :
    ((owners L T i).card : ℝ) ≤ s^power d o := by
  let V := Finset.univ.filter fun t : ↥T => i ∈ t.val
  let g : ↥T → Anchor P X J T := fun t => .inr (.inl t)
  let a : Anchor P X J T := .inl (.inl i.2)
  let b : Anchor P X J T := .inl (.inr i.1)
  let c : Anchor P X J T := .inr (.inr (L.slot i.1))
  have hv : (V.card : ℝ) ≤ s^o := by
    rcases V.eq_empty_or_nonempty with he|⟨t,ht⟩
    · rw [he,Finset.card_empty,Nat.cast_zero]
      exact pow_nonneg (by linarith) _
    apply le_trans _ (h₁.2 i ((h₂ _ t.property).1 (Finset.mem_filter.mp ht).2))
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
    exact fun t ht => Finset.mem_filter.mpr ⟨t.property,(Finset.mem_filter.mp ht).2⟩
  have he : owners L T i ⊆ insert a (insert b (insert c (V.image g))) := by
    intro z hz
    have hi := (Finset.mem_filter.mp hz).2
    simp only [Finset.mem_insert]
    rcases z with (x|p)|t|j
    · exact .inl (by rw [← ((mem_row L i x).mp hi).2])
    · exact .inr (.inl (by rw [← ((mem_col L i p).mp hi).2]))
    · exact .inr (.inr (.inr (Finset.mem_image_of_mem g
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))))
    exact .inr (.inr (.inl (by rw [← ((mem_square L i j).mp hi).1])))
  have hn : (owners L T i).card ≤ V.card + 3 := by
    apply (Finset.card_le_card he).trans
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)
  apply (Nat.cast_le.mpr hn).trans
  rw [Nat.cast_add,Nat.cast_ofNat,add_comm]
  exact (add_le_add le_rfl hv).trans (size_power hs d o).2.2.1

omit [Fintype P] [Fintype X] [Fintype J] in
theorem union_card_real {B C : Type*} [DecidableEq C] (S : Finset B) (R : B → Finset C)
    {a : ℝ} (h : ∀ z, ((R z).card : ℝ) ≤ a) :
    ((S.biUnion R).card : ℝ) ≤ S.card * a := by
  apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (Finset.sum_le_sum (s := S) (fun z _ => h z)).trans
  rw [Finset.sum_const,nsmul_eq_mul]

omit [Fintype J] in
theorem radius_card {a : ℝ} (ha : 0 ≤ a) (hn : ∀ i, ((A.net.near i).card : ℝ) ≤ a)
    (S : Finset (P × X)) : ((radius A.net S).card : ℝ) ≤ S.card * a^3 := by
  have hz (U : Finset (P × X)) := union_card_real U _ hn
  apply (hz (zone A.net (zone A.net S))).trans
  apply (mul_le_mul_of_nonneg_right (hz (zone A.net S)) ha).trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hz S) ha) ha).trans_eq
    (by ring)

end Papers.Paper01.Arrays
