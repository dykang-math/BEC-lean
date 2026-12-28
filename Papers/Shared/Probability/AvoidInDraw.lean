module

public import Papers.Shared.Probability.GreedyIndependent
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S W Z : Finset V} {m : ℕ} {K D A a : ℝ}

def skips (Z : Finset V) (w : Fin m → V) := ∀ i, w i ∉ Z

omit [Fintype V] in
theorem skips_cons {x : V} {w : Fin m → V} (hx : x ∉ Z) (h : skips Z w) :
    skips Z (prepend x w) := Fin.cases hx (fun i => h i)

theorem skips_flat {q : ↥W → Law (Fin m → V)} (hw : 0 < W.card)
    (ha : ∀ x : ↥W, a ≤ (q x).prob (skips Z)) :
    a * (flat hw).prob (fun x => x.val ∉ Z) ≤
      (firstThen (flat hw) Subtype.val q).prob (skips Z) := by
  rw [firstThen_prob,Law.prob,← Law.avg_mul]
  refine Law.avg_mono _ fun x _ => ?_
  by_cases hx : x.val ∈ Z
  · simp only [show flag (x.val ∉ Z) = 0 by simp [flag,hx],mul_zero]
    exact Law.prob_nonneg ..
  rw [show flag (x.val ∉ Z) = 1 by simp [flag,hx],mul_one]
  exact (ha x).trans ((q x).prob_mono fun _ _ h => skips_cons hx h)

theorem survival_step {m n z : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hn : 0 < n)
    (hd : (m+3)*D ≤ n) (hz : z ≤ 2*D) :
    a/(m+2)^3 ≤ a/(m+1)^3 * (1-z/n) := by
  have hc : z/n ≤ 2/(m+3) := by
    rw [div_le_div_iff₀ hn (by positivity)]
    linarith only [hd,mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ m+3)]
  refine le_trans (b := a/(m+1)^3 * ((m+1)/(m+3))) ?_
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [div_mul_div_comm]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (m+1)^3*(m+3) ≤ (m+1)*(m+2)^3 := by
      nlinarith [sq_nonneg m,pow_nonneg hm 3]
    linarith only [mul_le_mul_of_nonneg_left h ha]
  rw [le_sub_comm]
  exact hc.trans (by
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity)]
    linarith)

/-- The final pair can use any joint distribution with the indicated avoidance
probability. Before that pair each next point is uniform in the current pool. -/
theorem greedy_avoid (hp : 0 < K) (hd : K ≤ D) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hz : ∀ x ∈ W, ((zone G x).card:ℝ) ≤ D)
    (hl : ((m:ℝ)+2)*D + A ≤ W.card)
    (last : ∀ S ⊆ W, 2*D + A ≤ S.card →
      ∃ p : Law (Fin 2 → V), Valid G S (fun j => 4/((j:ℝ)*K)) p ∧
        ∀ Z : Finset V, (Z.card:ℝ) ≤ 2*D → a ≤ p.prob (skips Z)) :
    ∃ p : Law (Fin (m+2) → V), Valid G W (fun j => 4/((j:ℝ)*K)) p ∧
      ∀ Z : Finset V, (Z.card:ℝ) ≤ 2*D → a/((m:ℝ)+1)^3 ≤ p.prob (skips Z) := by
  induction m generalizing W with
  | zero =>
    simp only [Nat.cast_zero,zero_add] at hl
    simpa using last W (Finset.Subset.refl _) hl
  | succ m ih =>
    rw [Nat.cast_succ] at hl
    have hmp : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
    have hm : ((m:ℝ)+3)*D ≤ W.card := by linarith
    have hw : 0 < W.card := Nat.cast_pos.mp ((mul_pos (by positivity)
      (hp.trans_le hd)).trans_le hm)
    have hS (x : ↥W) : ∃ p : Law (Fin (m+2) → V),
        Valid G (W \ zone G x.val) (fun j => 4/((j:ℝ)*K)) p ∧
        ∀ Z : Finset V, (Z.card:ℝ) ≤ 2*D → a/((m:ℝ)+1)^3 ≤ p.prob (skips Z) := by
      apply ih (fun y hy => hz y (Finset.mem_sdiff.mp hy).1) _
        (fun S hs => last S (hs.trans Finset.sdiff_subset))
      have hh := (Nat.cast_le (α := ℝ)).mpr
        (Finset.card_le_card_sdiff_add_card (s := W) (t := zone G x.val))
      rw [Nat.cast_add] at hh
      linarith only [hl,hh,hz x x.property]
    choose q hq hh using hS
    refine ⟨_,valid_flat hp hw ?_ hq,?_⟩
    · rw [Nat.cast_add,Nat.cast_ofNat]
      linarith only [hm,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (m:ℝ)+3),
        Nat.cast_nonneg (α := ℝ) W.card]
    intro Z hZ
    rw [Nat.cast_succ,show (m:ℝ)+1+1 = m+2 by ring]
    exact (survival_step hmp ha (Nat.cast_pos.mpr hw) hm hZ).trans
      ((mul_le_mul_of_nonneg_left (flat_avoid hw Z) (by positivity)).trans
        (skips_flat hw (fun x => hh x Z hZ)))

end Papers.Shared.Draws
