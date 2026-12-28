module

public import Papers.Shared.GraphTheory.OrderSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Balance

open scoped Classical

open Draws PermutationStats
variable {V I : Type} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {R : SimpleGraph I}
  {X S : Finset V} {T : Finset I} {L : V → Finset I} {r : V → ℕ}
  {x y : V} {m d h k D : ℕ} {a e : ℝ} {c : V → Fin (d+1)}

omit [Fintype I] in
theorem forced_all (hr : ∀ x ∈ X, (G.neighborFinset x ∩ X).card*m < (T ∩ L x).card) :
    forced G X r L m T = X := by
  refine Finset.filter_true_of_mem fun x hx => ?_
  have hh : before G X r x ⊆ G.neighborFinset x ∩ X := by
    intro y hy
    obtain ⟨hy,e,_⟩ := mem_before.mp hy
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hy⟩
  exact (Nat.mul_le_mul_right m (Finset.card_le_card hh)).trans_lt (hr _ hx)

theorem sum_except (a : I → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, Fintype.card I * b < a i) (hT : ∃ j, j ∉ T) :
    ∑ i ∈ T, (a i + b) < ∑ i, a i := by
  obtain ⟨j,hj⟩ := hT
  have hl : (T.card:ℝ)*b < a j := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_univ _)) hb).trans_lt (h j)
  have hh : ∑ i ∈ insert j T, a i ≤ ∑ i, a i :=
    Finset.sum_le_univ_sum_of_nonneg fun i => (mul_nonneg (Nat.cast_nonneg _) hb).trans (h i).le
  rw [Finset.sum_insert hj] at hh
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith

/-- A list version of the balanced homomorphism argument using only
    finite orders. The small-set test may be checked in expectation. -/
theorem rank_balance [Nonempty I] (hd : G.maxDegree ≤ d) (X : Finset V)
    (L : V → Finset I) (D : ℕ) (target : I → ℝ)
    (hm : ∀ i S, miss R i S ≤ m) (hm' : d*m < Fintype.card I)
    (hr : ∀ T : Finset I, d*m < T.card → ∀ x ∈ X,
      (G.neighborFinset x ∩ X).card*m < (T ∩ L x).card)
    (ht : (X.card:ℝ) = ∑ i, target i)
    (ht' : ∀ i, (Fintype.card I:ℝ)*ripple (Fintype.card I) d ((D+1)*(d+1)) < target i)
    (he : 0 ≤ e) (hk : (2:ℝ)^Fintype.card I*(X.card*((d:ℝ)+1)^2) ≤ e^2)
    (hc : ∀ T : Finset I, T.Nonempty → T.card ≤ d*m →
      ∃ u : V → ℝ, (∀ x ∈ X, RankShare (group G X x).card m (T ∩ L x).card (u x)) ∧
        (∑ i ∈ T, target i) + (Fintype.card I:ℝ)*ripple (Fintype.card I) d ((D+1)*(d+1)) +
           e + X.card*(d/((D:ℝ)+1)) < ∑ x ∈ X, u x) :
    ∃ f : V → I, (∀ x ∈ X, f x ∈ L x) ∧
      (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → R.Adj (f x) (f y)) ∧
      ∀ i, (population X f {i}:ℝ) ≤ target i + ripple (Fintype.card I) d ((D+1)*(d+1)) := by
  let E := ripple (Fintype.card I) d ((D+1)*(d+1))
  have u (T : Finset I) : ∃ u : V → ℝ,
      (∀ x ∈ X, RankShare (group G X x).card m (T ∩ L x).card (u x)) ∧
        (T.Nonempty → T.card ≤ d*m → (∑ i ∈ T, target i) + (Fintype.card I:ℝ)*E +
           e + X.card*(d/((D:ℝ)+1)) < ∑ x ∈ X, u x) := by
    by_cases h : T.Nonempty ∧ T.card ≤ d*m
    · obtain ⟨u,hu,hu'⟩ := hc T h.1 h.2
      exact ⟨u,hu,fun _ _ => hu'⟩
    exact ⟨fun _ => 0,fun _ _ => ⟨zero_le_one,fun j _ => by simp⟩,
      fun hn h' => (h ⟨hn,h'⟩).elim⟩
  choose u hu hh using u
  obtain ⟨r,h₁,h₂,h₃⟩ := order_sample hd X L D m u hu he hk
  have hs : Schedule G R X r L m ((D+1)*(d+1)) := by
    refine ⟨fun x _ => h₁ x,fun x _ y _ => h₂ x y,fun x hx => ?_,hm⟩
    have h := (Finset.mem_filter.mp (show x ∈ forced G X r L m Finset.univ by
      rw [forced_all (hr _ (by simpa using hm'))];exact hx)).2
    simpa using h
  refine balanced_hom hs hd target ht.le fun T hn hj => ?_
  rcases le_or_gt T.card (d*m) with h|h
  · have hl := hh T hn h
    have h₄ := h₃ T
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have h₅ := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_univ T)) (Nat.cast_nonneg (α:=ℝ) E)
    unfold E at hl h₅
    linarith only [hl,h₄,h₅]
  rw [forced_all (hr T h),ht]
  exact sum_except target _ (by positivity) ht' hj

end Papers.Shared.Balance
