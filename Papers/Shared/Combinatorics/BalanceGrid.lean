module

public import Papers.Shared.Combinatorics.DominantGrid
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Balance

open scoped Classical

variable {I X : Type*} [Fintype I] [Fintype X] {K M n k g : ℕ}

/-- Every high score is strictly greater than every low score plus the gap. -/
structure Cut (b : I → ℕ) (g : ℕ) (T : Finset I) : Prop where
  some : T.Nonempty
  other : ∃ i, i ∉ T
  sep : ∀ i ∈ T, ∀ j ∉ T, b j + g < b i

theorem weight_gap (b : I → ℕ) (g : ℕ) {z : I} (hz : b z = 0)
    (hs : Fintype.card I * ((Fintype.card I + 1)*(g+1)) < ∑ i, b i) :
    ∃ T, Cut b g T := by
  let f (i) := b i / (g+1)
  let k := Fintype.card I
  obtain ⟨a,ha,hf⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.image f).card < (Finset.range (k+1)).card by
      rw [Finset.card_range]; exact Finset.card_image_le.trans_lt (by simp [k]))
  have hne (i) : f i ≠ a := fun e => hf (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
  refine ⟨Finset.univ.filter (fun i => a < f i),?_,⟨z,by simp [f,hz]⟩,?_⟩
  · by_contra h
    have hb (i : I) (_ : i ∈ Finset.univ) : b i ≤ (k+1)*(g+1) := by
      have hl : f i ≤ a := le_of_not_gt fun hi =>
        h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      exact ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp
        (show b i / (g+1) < k+1 from hl.trans_lt (Finset.mem_range.mp ha))).le
    exact hs.not_ge (by simpa [k] using Finset.sum_le_sum hb)
  intro i hi j hj
  have h₁ := (Nat.le_div_iff_mul_le (Nat.succ_pos g)).mp
    (show a+1 ≤ b i/(g+1) from (Finset.mem_filter.mp hi).2)
  have hj' : f j < a := lt_of_le_of_ne (le_of_not_gt (fun h =>
    hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hne j)
  have h₂ := (Nat.div_lt_iff_lt_mul (Nat.succ_pos g)).mp hj'
  rw [add_mul,one_mul] at h₁
  omega

/-- Discrete balance. A separated set of high priorities must attract
    some excess load, but small priority perturbations change loads little. -/
theorem balanced_choice [Nonempty I] (load : (I → ℕ) → I → ℝ) (target : I → ℝ)
    (g : ℕ) (e : ℝ)
    (hlow : ∀ b, ∃ i, load b i ≤ target i)
    (hclose : ∀ b w : I → ℕ, (∀ j, b j ≤ w j ∧ w j ≤ b j + Fintype.card I) →
      ∀ i, load b i ≤ load w i + e)
    (hcut : ∀ b T, Cut b g T → ∃ i ∈ T, target i + e < load b i) :
    ∃ b, ∀ i, load b i ≤ target i + e := by
  choose c hc using hlow
  let k := Fintype.card I
  obtain ⟨b,hs,hb⟩ := grid_cover (k*((k+1)*(g+1)) + k) c
  have h (i) (hi : 0 < b i) : load b i ≤ target i + e := by
    obtain ⟨w,rfl,hw⟩ := hb i hi
    exact (hclose b w hw _).trans (add_le_add_left (hc _) _)
  refine ⟨b,fun i => ?_⟩
  rcases Nat.eq_zero_or_pos (b i) with he | he
  · obtain ⟨T,hT⟩ := weight_gap b g he (Nat.lt_of_add_lt_add_right hs)
    obtain ⟨j,hj,hh⟩ := hcut b T hT
    obtain ⟨z,hz⟩ := hT.other
    exact False.elim (hh.not_ge (h j (lt_of_le_of_lt (Nat.zero_le _) (hT.sep j hj z hz))))
  exact h i he

end Papers.Shared.Balance
