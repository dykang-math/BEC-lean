module

public import Papers.Shared.GraphTheory.CandidateUpdate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

variable {V W I : Type} {X Y F : Finset V} {B S T A : Finset W}
  {x y z : V} {v : W} {C D : V → Finset W} {d c : ℕ} {ζ ε p u τ ρ a : ℝ}

variable {G : SimpleGraph W} [DecidableRel G.Adj] {b : ℝ}

/-- One moving row against all rows in its own part. If both change
    together, charge the trivial bound for that pair. -/
theorem raised_sum (hc : ∀ z ∈ F, C z ⊆ B) (hf : (F.card:ℝ) ≤ 2*c)
    (hb : (B.card:ℝ) ≤ 2*c) (hx : ((F ∩ X).card:ℝ) ≤ ζ*c)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ F)
    (hm : D y = narrow G v (C y)) (hs : ∀ z ∈ F, z ∉ X → D z = C z)
    (he : fee G a c F C y v ≤ ζ*(c:ℝ)^2) :
    ∑ z ∈ F, raised B C D y z ≤ 10*ζ*(c:ℝ)^3 := by
  let e := fun z => |discrepancy G a (C y ∩ C z) v|
  let b := |discrepancy G a (C y) v|
  have h₀ : D y ⊆ B := hm ▸ (show narrow G v (C y) ⊆ B from
    (Finset.filter_subset _ _).trans (hc y hy))
  have h (z) (hz : z ∈ F) : raised B C D y z ≤
      2*c*(b + e z) + (if z ∈ X then (2*(c:ℝ))^2 else 0) := by
    have hpos : 0 ≤ 2*c*(b + e z) := by unfold b e;positivity
    by_cases hzx : z ∈ X
    · rw [ite_eq_left hzx]
      exact (raised_upper h₀).trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans
        (le_add_of_nonneg_left hpos))
    rw [ite_eq_right hzx,add_zero,raised,hm,hs z hz hzx]
    exact max_le hpos (narrowed_excess (hc z hz) hb ha G v)
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul]
  change (c:ℝ)*b + (∑ z ∈ F, e z) ≤ ζ*(c:ℝ)^2 at he
  have hn : 0 ≤ ∑ z ∈ F, e z := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hf (show 0 ≤ (c:ℝ)*b by unfold b;positivity)
  have hp := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) c)
  have hu := mul_le_mul_of_nonneg_left hx (sq_nonneg (c:ℝ))
  linarith only [hh,hp,hu,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) c),
    mul_nonneg (sq_nonneg (c:ℝ)) (show 0 ≤ ζ*c from (Nat.cast_nonneg _).trans hx)]

theorem update_potential (hc : ∀ z ∈ F, C z ⊆ B) (hf : (F.card:ℝ) ≤ 2*c)
    (hb : (B.card:ℝ) ≤ 2*c) (hx : ((F ∩ X).card:ℝ) ≤ ζ*c)
    (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ y ∈ F ∩ X, D y = narrow G v (C y))
    (hs : ∀ z ∈ F, z ∉ X → D z = C z)
    (he : ∀ y ∈ F ∩ X, fee G a c F C y v ≤ ζ*(c:ℝ)^2) :
    potential B F D ≤ potential B F C + (F ∩ X).card*(20*ζ*(c:ℝ)^3) := by
  exact (potential_growth hs (fun y hy =>
      raised_sum hc hf hb hx ha (Finset.mem_inter.mp hy).1 (hm y hy) hs (he y hy))).trans_eq
    (by ring)

end Papers.Shared.Regular
