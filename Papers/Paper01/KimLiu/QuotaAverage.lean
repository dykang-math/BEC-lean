module

public import Papers.Paper01.KimLiu.RankQuota
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws PermutationStats
variable {V I : Type} [Fintype V] {H : SimpleGraph V}
  {R : SimpleGraph I} {X S P Y : Finset V} {T B C : Finset I} {i : I}
  {d m k q j t r h : ℕ} {a b ε θ α δ : ℝ}

variable {Ω : Type} [Fintype Ω] {p : Law Ω} {L : Ω → Finset I}

theorem visible_mean (T : Finset I)
    (hp : ∀ i, a ≤ p.prob (fun ω => i ∈ L ω)) :
    (T.card:ℝ)*a ≤ p.avg (fun ω => ((T ∩ L ω).card:ℝ)) := by
  have hs := Finset.sum_le_sum (s := T) (fun i _ => hp i)
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  apply hs.trans
  unfold Law.prob
  rw [← p.avg_sum T (fun i ω => flag (i ∈ L ω))]
  refine le_of_eq (p.avg_congr (fun ω _ => ?_))
  rw [count_flags]
  exact congrArg (fun Z : Finset I => (Z.card:ℝ)) (by ext; simp)

theorem quota_expected (hq : 0 < q) (hm : 0 < m) (ht : T.Nonempty) (hu : T.card ≤ q*m)
    (hp : ∀ i, a ≤ p.prob (fun ω => i ∈ L ω)) :
    max (T.card:ℝ) m * a ≤
      (q:ℝ)*m*p.avg (fun ω => rankQuota q m (T ∩ L ω).card) := by
  rcases le_total m T.card with h|h
  · rw [max_eq_left (by exact_mod_cast h),← p.avg_mul]
    exact (visible_mean T hp).trans (p.avg_mono fun ω _ =>
      quota_mono_top hq hm ((Finset.card_le_card Finset.inter_subset_left).trans hu))
  rw [max_eq_right (by exact_mod_cast h)]
  obtain ⟨i,hi⟩ := ht
  apply (mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg (α:=ℝ) m)).trans
  apply le_trans _ (le_of_eq (p.avg_mul _ (fun ω => rankQuota q m (T ∩ L ω).card)))
  apply p.markov (fun ω => mul_nonneg (by positivity) (quota_unit hq hm _).1)
  intro ω hw
  exact quota_first hq hm (Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,hw⟩⟩)

/-- At most h*m colors are lost, both in each outcome and for each
    individual color in expectation. Here h is zero or one. -/
theorem quota_alternative (hq : 0 < q) (hm : 0 < m) (ht : T.Nonempty)
    (hh : h ≤ 1) (hk : 0 < k)
    (hp : ∀ i, 1 - h*(m:ℝ)/k ≤ p.prob (fun ω => i ∈ L ω))
    (hz : ∀ ω, T.card ≤ (T ∩ L ω).card + h*m) :
    let z := max (T.card:ℝ) m / k
    let v := p.avg fun ω => rankQuota q m (T ∩ L ω).card
    v = 1 ∨ z * k ≤ (q:ℝ)*m*v + (h:ℝ)*m*z := by
  intro z v
  rcases le_or_gt T.card (q*m) with hT|hT
  · right
    have hh := quota_expected hq hm ht hT hp
    have he : z * k = max (T.card:ℝ) m := div_mul_cancel₀ _ (by positivity)
    rw [← he] at hh
    have he' : z * k * (1 - h*(m:ℝ)/k) = z*k - (h:ℝ)*m*z := by field_simp
    rw [he'] at hh
    exact sub_le_iff_le_add.mp hh
  left
  refine (p.avg_congr (g := fun _ => 1) (fun ω _ => ?_)).trans (p.avg_const 1)
  have hs := hz ω
  have hl := Nat.mul_le_mul_right m hh
  have hq' := Nat.sub_mul q 1 m
  have := Nat.le_mul_of_pos_left m hq
  have he : (q-1)*m < (T ∩ L ω).card := by omega
  simp [rankQuota,he]

end Papers.Paper01.KimLiu
