module

public import Papers.Paper01.Coloring.SeatHypotheses
public import Papers.Paper01.GraphPackingProof
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared

variable {V I : Type} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {m : ℝ}

  {q : ℝ}

theorem Problem.seat_bounds (h : Problem s γ β G Γ n T B) (hs : Ready s L β)
    (hb : Boost s γ β q L) (hm : L ≤ m) (he : Fintype.card I*m = (Fintype.card V:ℝ)) :
    SeatBounds s (γ/8) q ((1+q/20)*Fintype.card I) ((1+q/20)*m) G n T B := by
  have ha := hb.slow.trans h.colors
  have hk := hs.pos.trans_le ha
  have hm' := hs.pos.trans_le hm
  have hu := (mul_pos hk hm').trans_eq he
  have ht := h.top_fit hk he hm' hs hb hm
  have h₁ : 1 ≤ 1+q/20 := by linarith [hb.pos]
  have h₂ := le_mul_of_one_le_left hk.le h₁
  refine ⟨seats_card.trans h.total,Nat.cast_pos.mp hu,by linarith [hs.largeL,hs.slow],
    hb.pos,hb.par,h.seat_forbid hs hb he hm' ht,h.seat_degree hb (Nat.cast_pos.mp hu),
    ht,hb.low.trans_le (ha.trans h₂),hb.low.trans_le
      (hm.trans (le_mul_of_one_le_left hm'.le h₁)),?_,h.seat_z2 hb he hu ht,
    fun Z hz => (h.tests Z hz).trans (by linarith only [h₂]),hb.polynomial hk.le,
    fun hz => hb.polynomial hm'.le ((h.max_ge_mean hk he).trans hz)⟩
  rw [mul_mul_mul_comm,← sq,he]
  exact mul_le_mul_of_nonneg_right hb.factor hu.le

open Filter

def LargeAt (s γ β : ℝ) : Prop :=
  ∀ (V I : Type) [Fintype V] [Fintype I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Γ : SimpleGraph I) [DecidableRel Γ.Adj] (n : I → ℕ) (T : Finset (Finset V))
    (B : V → I → Prop), Problem s γ β G Γ n T B →
    cutoff γ * Fintype.card I < (Fintype.card V:ℝ) → Solvable s G Γ n T B

/-- Fix both polynomial exponents before the graphs, the sizes and the tests. -/
theorem Regime.large_colors {α : Type*} {l : Filter α} {f g b : α → ℝ}
    (h : Regime l f g b) : ∀ᶠ i in l, LargeAt (f i) (g i) (b i) := by
  obtain ⟨s₀,_,hp⟩ := lemma41 2 4
  filter_upwards [h.ready,h.gamma,h.upper,h.large.eventually (eventually_ge_atTop (s₀:ℝ))]
    with i hs hg hu hx
  intro V I _ _ G _ Γ _ n T B hd hm
  have hk : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr (hd.pos (by linarith [hs.large]))
  have ht := (lt_div_iff₀ hk).mpr hm
  have hc := hd.seat_bounds hs (hs.boost hg hu) ht.le (mul_div_cancel₀ _ hk.ne')
  exact hc.solve hp hx hd.divided

end Papers.Paper01.Coloring
