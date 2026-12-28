module

public import Papers.Shared.GraphTheory.RowVisits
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

variable {H : SimpleGraph V} [DecidableRel H.Adj] {U R : Finset V}

/-- Per-part accounting. Charges depend on the number of contacts
    with the embedded vertices R, not on the total time elapsed. -/
def Charged (H : SimpleGraph V) [DecidableRel H.Adj] (R F : Finset V)
    (B : Finset W) (C : V → Finset W) (c : ℕ) (ζ : ℝ) :=
  potential B F C ≤ visits H F R * (20*ζ*(c:ℝ)^3)

theorem Charged.start (h : ∀ y ∈ F, C y = B) : Charged H ∅ F B C c ζ := by
  have hh : potential B F C = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    apply Finset.sum_eq_zero
    intro z hz
    simp [excess,h y hy,h z hz]
  simp [Charged,hh,visits,hitsIn]

theorem Charged.step [Fintype V] (h : Charged H R F B C c ζ) (hx : x ∉ R)
    (hF : F ⊆ X) (hd : H.maxDegree ≤ d) (hh : (d:ℝ) ≤ ζ*c)
    (hc : ∀ z ∈ F, C z ⊆ B) (hf : (F.card:ℝ) ≤ 2*c)
    (hb : (B.card:ℝ) ≤ 2*c) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ y ∈ touched H X x, D y = narrow G v (C y))
    (hs : ∀ z ∈ X, z ∉ touched H X x → D z = C z)
    (he : ∀ y ∈ F ∩ touched H X x, fee G a c F C y v ≤ ζ*(c:ℝ)^2) :
    Charged H (insert x R) F B D c ζ := by
  have hl : ((F ∩ touched H X x).card:ℝ) ≤ ζ*c :=
    (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_right).trans
      (touched_small hd X x))).trans hh
  unfold Charged
  rw [visits_insert hF hx,add_mul]
  apply le_trans _ (add_le_add h (le_refl _))
  exact update_potential hc hf hb hl ha (fun y hy => hm y (Finset.mem_inter.mp hy).2)
    (fun y hy => hs y (hF hy)) he

theorem Charged.bound [Fintype V] (h : Charged H R F B C c ζ) (hd : H.maxDegree ≤ d)
    (hf : (F.card:ℝ) ≤ 2*c) (hc : 0 < c) (hz : 0 < ζ)
    (he : 40*d*ζ < (ρ*τ)^2) : potential B F C < (ρ*τ)^2*(c:ℝ)^4 := by
  apply lt_of_le_of_lt h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((visits_le hd R F).trans
    (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))) (show 0 ≤ 20*ζ*(c:ℝ)^3 by positivity))
  linarith only [mul_lt_mul_of_pos_right he (show 0 < (c:ℝ)^4 by positivity)]

end Papers.Shared.Regular
