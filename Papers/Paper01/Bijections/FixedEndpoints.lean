module

public import Papers.Paper01.Bijections.DisjointCosts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

variable {k : I} {l : J} {S U Z : Finset V} {Y : Finset W} {α β : ℝ}

omit [Fintype I] in
theorem Lines.batch_hits (h : Lines G F ε T A B C) (hi : S ⊆ A.part i)
    (hj : Z ⊆ A.batch j) (ha : 0 ≤ α) (hh : ∀ x ∈ Z, hit G x S ≤ α) :
    ∑ x ∈ Z, hit G x S ≤ 2*α + priceOf S*(ε^3*width G) := by
  let P := fun x => ε^15*width G < into G x (A.part i)
  rw [← Finset.sum_filter_add_sum_filter_not _ P]
  apply add_le_add
  · have hc := (Finset.card_le_card (Finset.filter_subset_filter P hj)).trans (h.few i j)
    apply (Finset.sum_le_sum (fun x hx => hh x (Finset.mem_filter.mp hx).1)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha
  have hl : Z.filter (fun x => ¬P x) ⊆ lights G ε A i j := by
    intro x hx
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hj hx,le_of_not_gt hp⟩
  rw [hit_sum]
  exact mul_le_mul_of_nonneg_left ((arcs_mono G hl hi).trans (h.light i j)) (priceOf_nonneg S)

omit [Fintype I] in
theorem Lines.from_cell (h : Lines G F ε T A B C) (he : Room ε T) (hi : S ⊆ A.part i)
    (hp : priceOf S ≤ 4/(ε*width G)) (j : J) :
    ∑ x ∈ A.batch j, hit G x S ≤ 3 := by
  have he' := he.pos
  have hw := width_pos G
  apply (h.batch_hits hi (Finset.Subset.refl _) zero_le_one (fun _ _ => hit_one ..)).trans
  have hm := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ ε^3*width G)
  rw [show 4/(ε*width G)*(ε^3*width G) = 4*ε^2 by field_simp] at hm
  linarith only [hm,he.shrink (by decide : 2 ≤ 2),he.one]

omit [Fintype I] in
theorem Lines.price_full (h : Lines G F ε T A B C) (he : Room ε T) (i) :
    priceOf (A.values i) ≤ 2 / width G := by
  rw [priceOf]
  have hw := width_pos G
  exact (one_div_le_one_div_of_le (by positivity) (h.many he i)).trans_eq
    (by rw [one_div,inv_div])

def mild (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A : Side V I J)
    (i : I) (j : J) := (A.batch j).filter fun x => into G x (A.part i) ≤ ε*width G

omit [Fintype I] in
theorem Lines.from_mild (h : Lines G F ε T A B C) (he : Room ε T) (i : I) (j : J) :
    ∑ x ∈ mild G ε A i j, hit G x (A.values i) ≤ 6*ε := by
  have hw := width_pos G
  have he' := he.pos
  have hl := h.price_full he i
  have hh (x) (hx : x ∈ mild G ε A i j) : hit G x (A.values i) ≤ 2*ε := by
    have hi : into G x (A.values i) ≤ into G x (A.part i) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter
        (Finset.Subset.refl _) Finset.sdiff_subset))
    exact (mul_le_mul hl (hi.trans (Finset.mem_filter.mp hx).2) (into_nonneg ..)
      (by positivity)).trans_eq (by field_simp)
  apply (h.batch_hits (i := i) (S := A.values i) Finset.sdiff_subset (j := j) (Finset.filter_subset _ _)
    (by positivity) hh).trans
  have hm := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ε^3*width G)
  rw [show 2/width G*(ε^3*width G) = 2*ε^3 by field_simp] at hm
  linarith only [hm,he.shrink (by decide : 2 ≤ 3),he.pos]

theorem Lines.from_given (h : Lines G F ε T A B C) (he : Room ε T) (x : V) :
    ∑ i, hit G x (A.values i) ≤ 2 := by
  have hw := width_pos G
  exact (h.divided.hit_sum G x Finset.univ A.values (fun _ _ => Finset.sdiff_subset)
    (by positivity) (fun i _ => h.price_full he i)).trans_eq (div_mul_cancel₀ _ hw.ne')

end Papers.Paper01.Table
