module

public import Papers.Shared.GraphTheory.PotentialGrowth
public import Papers.Shared.GraphTheory.RegularDiscrepancy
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

def narrow (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) (S : Finset W) :=
  S.filter (G.Adj v)

def fee (G : SimpleGraph W) [DecidableRel G.Adj] (a : ℝ) (c : ℕ) (F : Finset V)
    (C : V → Finset W) (y : V) (v : W) :=
  c*|discrepancy G a (C y) v| +
    ∑ z ∈ F, |discrepancy G a (C y ∩ C z) v|

theorem narrow_inter (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) (S T : Finset W) :
    narrow G v S ∩ T = narrow G v (S ∩ T) := by
  ext
  simp only [narrow,Finset.mem_inter,Finset.mem_filter]
  tauto

theorem fee_nonneg (G : SimpleGraph W) [DecidableRel G.Adj] (a : ℝ) (c : ℕ)
    (F : Finset V) (C : V → Finset W) (y : V) (v : W) :
    0 ≤ fee G a c F C y v :=
  add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem narrowed_excess (ht : T ⊆ B) (hb : (B.card:ℝ) ≤ 2*c)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) :
    excess B (narrow G v S) T - excess B S T ≤
      2*c*(|discrepancy G a S v| + |discrepancy G a (S ∩ T) v|) := by
  have ht' := (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card ht)).trans hb
  have hh : a*((B.card:ℝ)*(S ∩ T).card - S.card*(T.card:ℝ)) ≤ excess B S T :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha.1).trans
      (mul_le_of_le_one_left (excess_nonneg _ _ _) ha.2)
  have h₁ := mul_le_mul (neg_le_abs (discrepancy G a S v)) ht'
    (Nat.cast_nonneg _) (abs_nonneg _)
  have h₂ := mul_le_mul (le_abs_self (discrepancy G a (S ∩ T) v)) hb
    (Nat.cast_nonneg _) (abs_nonneg _)
  rw [sub_le_iff_le_add]
  apply max_le (add_nonneg (by positivity) (excess_nonneg _ _ _))
  rw [narrow_inter]
  change (B.card:ℝ)*hitsIn G v (S ∩ T) - hitsIn G v S*(T.card:ℝ) ≤ _
  unfold discrepancy at h₁ h₂ ⊢
  linarith only [h₁,h₂,hh]

theorem narrow_lower (hc : 0 < c) (h : fee G a c F C y v ≤ ζ*(c:ℝ)^2) :
    a*(C y).card - ζ*c ≤ ((narrow G v (C y)).card:ℝ) := by
  have hh : |discrepancy G a (C y) v| ≤ ζ*c := by
    apply le_of_mul_le_mul_left _ (show 0 < (c:ℝ) by positivity)
    exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg (s := F)
      (fun z _ => abs_nonneg (discrepancy G a (C y ∩ C z) v)))) (h.trans_eq (by ring))
  have he := (abs_le.mp hh).1
  unfold discrepancy at he
  change _ ≤ (hitsIn G v (C y):ℝ)
  linarith only [he]

end Papers.Shared.Regular
