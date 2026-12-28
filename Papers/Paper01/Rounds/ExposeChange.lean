module

public import Papers.Paper01.Rounds.RetentionChange

@[expose] public section

noncomputable section

namespace Papers.Paper01.Rounds

open scoped Classical
open Papers.Shared.PermutationStats

open Papers.Shared Shared.Coins MeasureTheory

variable {I : Type*} [LinearOrder I] {D : Network I} {w : I → ℝ} {p : Bias I}
  {i k : I} {S U : Finset I} {x y : I → Bool}
     {Φ : (I → Bool) → ℝ} {f : I → ℝ}

theorem wins_congr (e : ∀ k ∈ D.near i, x k = y k) : wins D x i ↔ wins D y i := by
  unfold wins
  rw [e _ (D.self i)]
  exact and_congr_right' (forall_congr' fun k =>
    forall_congr' fun hk => by rw [e k (earlier_sub D i hk)])

theorem changed_after (h : ∀ j, j ≠ i → x j = y j) (hne : k ≠ i)
    (hd : ¬ (wins D x k ↔ wins D y k)) :
    i < k ∧ k ∈ D.near i ∧ x k = true ∧ y k = true := by
  have ha : i ∈ earlier D k := by
    by_contra hn
    apply hd
    unfold wins
    rw [h _ hne]
    exact and_congr_right' (forall_congr' fun j =>
      forall_congr' fun hj => by rw [h j (fun he => hn (he ▸ hj))])
  have hb : x k = true := by
    by_contra hf
    apply hd
    simp [wins,← h k hne,hf]
  exact ⟨(Finset.mem_filter.mp ha).2, D.symm (earlier_sub D k ha), hb,(h k hne).symm.trans hb⟩

theorem difference_pin (D : Network I) (p : Bias I) (hs : ∀ k ∈ S, k < i)
    (x y : I → Bool) (k : I) :
    difference D (p.live (fill S x (pin i true y))) (p.live (fill S x (pin i false y))) k ≤
      (if k = i then 1 else 0) + (if k ∈ D.near i then flag (y k = true) else 0) := by
  by_cases hk : k = i
  · subst k
    rw [ite_eq_left rfl,ite_eq_left (D.self i)]
    exact (abs_flag_le _ _).trans (le_add_of_nonneg_right (flag_nonneg _))
  rw [ite_eq_right hk, zero_add]
  let u := p.live (fill S x (pin i true y))
  let v := p.live (fill S x (pin i false y))
  by_cases hw : wins D u k ↔ wins D v k
  · change |flag (wins D u k) - flag (wins D v k)| ≤ _
    rw [hw,sub_self,abs_zero]
    split
    · exact flag_nonneg _
    exact le_rfl
  have he (j : I) (hj : j ≠ i) : u j = v j := by
    apply p.live_congr
    by_cases hj' : j ∈ S
    · rw [fill_in hj',fill_in hj']
    rw [fill_out hj',fill_out hj',pin_ne hj,pin_ne hj]
  obtain ⟨hlt,hn,hu,_⟩ := changed_after he hk hw
  have hy := p.live_true hu
  rw [fill_out (fun h => (hs k h).asymm hlt),pin_ne hk] at hy
  rw [ite_eq_left hn,flag,ite_eq_left hy]
  exact abs_flag_le _ _

variable [Fintype I]

theorem cost_pin (D : Network I) (p : Bias I) (hs : ∀ k ∈ S, k < i)
    (x y : I → Bool) (hf : ∀ i, 0 ≤ f i) :
    (∑ k, f k * difference D (p.live (fill S x (pin i true y)))
      (p.live (fill S x (pin i false y))) k) ≤
    f i + ∑ k ∈ D.near i, f k * flag (y k = true) := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    mul_le_mul_of_nonneg_left (difference_pin D p hs x y k) (hf k))).trans
  simp only [mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_mem,Finset.univ_inter,le_refl]

def sensitivity (D : Network I) (w f : I → ℝ) := boost D w 1 (boost D w 2 f)

theorem Changes.differences (hc : Changes D w p Φ f) (h : Round D w p)
    (hf : ∀ i, 0 ≤ f i) :
    Differences p (fun x => Φ (p.live x)) (sensitivity D w f) := by
  intro i S hs x
  let g := boost D w 2 f
  have hg : ∀ i, 0 ≤ g i := h.toLoad.boost_nonneg (by norm_num) hf
  have hi : i ∉ S := fun hi => (lt_irrefl i) (hs _ hi)
  unfold Bias.expose
  simp only [← fill_pin hi]
  apply (p.abs_avg_sub _ _).trans
  apply le_trans (b := p.avg (fun y => g i + ∑ k ∈ D.near i, g k * flag (y k = true)))
  · apply p.avg_mono
    intro y
    exact (hc.retentions h hf (p.live_pos h.rate_lt _) (p.live_pos h.rate_lt _)).trans
      (cost_pin D p hs x y hg)
  rw [p.avg_add,p.avg_const,p.avg_sum _ (fun k y => g k * flag (y k = true))]
  simp only [p.avg_mul,p.proposal_prob]
  change g i + _ ≤ g i + 1 * ∑ k ∈ D.near i, w k * g k
  rw [one_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h.le_weight k) (hg k)

end Papers.Paper01.Rounds
