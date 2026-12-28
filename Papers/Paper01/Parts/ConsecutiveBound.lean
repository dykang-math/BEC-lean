module

public import Papers.Paper01.Parts.TestCounts
public import Papers.Paper01.Bijections.TableScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.GraphCounts
open Papers.Shared.Batches Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a L ν : ℝ} {f : Frame G ε} {z x : V} {S U : Finset V}
  {T : V → Finset (Finset V)} {I : Finset f.Node}

open Table

/-- The truncated degree sum for arbitrary nonnegative weights, including
the weights from the fixed-assignment rectangles in Section 8. -/
theorem Ordered.truncated (h : Ordered f T) (hz : z ∈ f.Z)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : 0 ≤ ν) (hl : 0 ≤ L)
    (hb : ∀ U ∈ T z, ∑ x ∈ U, w x ≤ ν) :
    ∑ x ∈ (cluster G ε z)ᶜ, w x * min (into G x (cluster G ε z)) L ≤
      ν * (L + boundary G (cluster G ε z) / width G) := by
  have hr := (h z hz).estimate w ν L hn hl (fun x _ => hw x) hb
  rw [← senders_arcs]
  apply le_trans _ hr
  apply le_of_eq
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro x hx hh
  have he : into G x (cluster G ε z) = 0 :=
    le_antisymm (le_of_not_gt (fun hi => hh (Finset.mem_filter.mpr ⟨hx,hi⟩)))
      (into_nonneg _ _ _)
  rw [he,min_eq_left hl,mul_zero]

theorem Ordered.truncated_le (h : Ordered f T) (hf : Candidates f γ a) (hz : z ∈ f.Z)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : 0 ≤ ν) (hl : 0 ≤ L)
    (hb : ∀ U ∈ T z, ∑ x ∈ U, w x ≤ ν) :
    ∑ x ∈ (cluster G ε z)ᶜ, w x * min (into G x (cluster G ε z)) L ≤
      ν * (L + a*width G) := by
  apply (h.truncated hz w hw hn hl hb).trans
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl _) hn
  rw [div_le_iff₀ (width_pos G),mul_assoc,← sq]
  exact hf.cut z hz

theorem light_budget (he : Room ε L) (ha : a ≤ ε^60) :
    2 * L * (ε^15 + a) ≤ ε^13 := by
  have hp := he.pos
  have hl := zero_le_one.trans he.test
  have ha' := ha.trans (pow_le_pow_of_le_one hp.le he.one (by decide : 15 ≤ 60))
  have hu : ε * L ≤ 1 := he.sqrt.trans (Real.sqrt_le_one.mpr he.one)
  have hh := mul_le_mul_of_nonneg_right hu (pow_pos hp 14).le
  have hs := mul_le_mul_of_nonneg_right he.small (pow_pos hp 13).le
  linarith only [mul_le_mul_of_nonneg_left ha' hl,hh,hs,pow_pos hp 13]

theorem Ordered.light_sum (h : Ordered f T) (hf : Candidates f γ a) (he : Room ε L)
    (hz : z ∈ f.Z) (ho : S ⊆ (cluster G ε z)ᶜ)
    (hl : ∀ x ∈ S, into G x (cluster G ε z) ≤ ε^15 * width G)
    (ht : ∀ U ∈ T z, ((U ∩ S).card:ℝ) ≤ 2*L) :
    arcs G S (cluster G ε z) ≤ ε^13 * width G := by
  let w := fun x => if x ∈ S then (1:ℝ) else 0
  have hp := he.pos
  have hb : ∀ U ∈ T z, ∑ x ∈ U, w x ≤ 2*L := by
    intro U hU
    have heq : U.filter (fun x => x ∈ S) = U ∩ S := by ext; simp
    simp only [w,Finset.sum_boole,heq]
    exact ht U hU
  have hu := h.truncated_le hf hz w (by intro x; dsimp [w]; split <;> norm_num)
    (mul_nonneg (by norm_num) (zero_le_one.trans he.test))
    (mul_nonneg (pow_pos he.pos 15).le (width_pos G).le) hb
  refine le_trans ?_ (hu.trans ?_)
  · apply le_of_eq
    have hs : S = (cluster G ε z)ᶜ.filter (fun x => x ∈ S) := by
      ext x
      simp only [Finset.mem_filter,iff_and_self]
      exact fun hx => ho hx
    simp only [w,ite_mul,one_mul,zero_mul,← Finset.sum_filter,← hs]
    exact Finset.sum_congr rfl fun i hi => (min_eq_left (hl i hi)).symm
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (light_budget he hf.small) (width_pos G).le

end Papers.Paper01.Parts
