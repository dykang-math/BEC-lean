module

public import Papers.Paper01.Rounds.Forecast
public import Papers.Paper01.Rounds.PairChance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}

def pairCount (D : Network I) (S : Finset I) (x : I → Bool) :=
  ∑ e ∈ separated D S, flag (alone D S x e.1 e.2)

theorem pairCount_le (D : Network I) (S : Finset I) (x : I → Bool) :
    pairCount D S x ≤ 2 := by
  let B := (separated D S).filter fun e => alone D S x e.1 e.2
  have hb : B.card ≤ 2 := by
    rcases B.eq_empty_or_nonempty with he|⟨⟨i,k⟩,h⟩
    · simp [he]
    exact alone_card _ _ _ (Finset.mem_filter.mp h).2
  have he : pairCount D S x = (B.card : ℝ) := by
    simp [pairCount,flag,B]
  rw [he]
  exact_mod_cast hb

variable [Fintype I]

theorem Round.two_after (h : Round D w p) (r : ℕ)
    (he : (i,k) ∈ separated D S) (ha : alone D S x i k) :
    2 ≤ ∑ j ∈ S, after D 0 w p r x j := by
  obtain ⟨hi,hk,hn⟩ := mem_separated.mp he
  have hne : i ≠ k := fun t => hn (t ▸ D.self i)
  obtain ⟨hwi,hwk⟩ := alone_wins hn ha
  apply le_trans _ (Finset.sum_le_sum (s := S) fun j _ => h.after_ge r x j)
  have ht : ({i,k} : Finset I) ⊆ S := by
    intro j hj
    simp at hj
    rcases hj with rfl|rfl <;> assumption
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := chosen D x) ht
    (fun _ _ _ => flag_nonneg _))
  rw [Finset.sum_pair hne]
  norm_num [chosen,flag,hwi,hwk]

theorem Round.bonus (h : Round D w p) (r : ℕ) (S : Finset I) (x : I → Bool) :
    1 - (∑ i ∈ S, after D 0 w p r x i) + pairCount D S x / 2 ≤
      margin S (after D 0 w p r x) := by
  by_cases hb : ∃ e ∈ separated D S, alone D S x e.1 e.2
  · obtain ⟨⟨i,k⟩,he,ha⟩ := hb
    apply le_trans _ (le_max_right ..)
    linarith only [h.two_after r he ha, pairCount_le D S x]
  push Not at hb
  have hz : pairCount D S x = 0 :=
    Finset.sum_eq_zero (fun e he => by simp [flag,hb e he])
  rw [hz,zero_div,add_zero]
  exact le_max_left ..

theorem Round.expected_pairs (h : Round D w p) (hs : ∑ j ∈ S, w j ≤ 1) :
    θ^2/2 * (∑ e ∈ separated D S, w e.1 * w e.2) ≤ p.avg (pairCount D S) := by
  unfold pairCount
  rw [Finset.mul_sum,p.avg_sum (separated D S) (fun e x => flag (alone D S x e.1 e.2))]
  refine Finset.sum_le_sum ?_
  rintro ⟨i,k⟩ he
  exact h.alone_lower hs (mem_separated.mp he).2.2

theorem Round.first_surplus (h : Round D w p) (hs : ∑ j ∈ S, w j ≤ 1) (r : ℕ) :
    1 - (∑ i ∈ S, w i) + θ^2/4 * (∑ e ∈ separated D S, w e.1 * w e.2) ≤
      p.avg (fun x => margin S (after D 0 w p r x)) := by
  have he := p.avg_mono (h.bonus r S)
  simp only [div_eq_mul_inv] at he
  rw [p.avg_add,p.avg_sub,p.avg_const,p.avg_sum _ (fun i x => after D 0 w p r x i),
    p.avg_mul_right] at he
  simp only [h.expected_after] at he
  have hu : ∑ i ∈ S, forecast 0 w (r+1) i ≤ ∑ i ∈ S, w i := by
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [forecast,Pi.zero_apply,zero_add]
    exact mul_le_of_le_one_left (h.nonneg i) (sub_le_self _ (pow_pos rho_pos _).le)
  linarith only [he,hu,h.expected_pairs hs]

end Papers.Paper01.Rounds
