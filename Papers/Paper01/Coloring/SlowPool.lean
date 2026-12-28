module

public import Papers.Paper01.Coloring.FullClasses
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}

  {H J : Type*} [Fintype H] [Fintype J] {P : SimpleGraph H} [DecidableRel P.Adj]
  {W : Finset H} {w : Watch H V} {Y' : J → Finset H} {k ℓ : ℕ} {R : ℝ}


open Papers.Shared.Reserve

variable {p r : ℕ} {S Z X₀ : Finset H} {D : Fin p → Finset H}

/-- If inflation returned a scale larger than L^7, lower it to L^7.
This retains the triangle gap and still leaves room for all dummy vertices. -/
theorem SmallClasses.slow_inflate (hc : SmallClasses s L β Γ n T) (hs : Vast s γ L β)
    (h : Problem s γ β G Γ n T B) :
    ∃ R, Inflate s (Fintype.card I) γ β (popular L n).card (peak L n) (extras L n) R ∧
      R^16 ≤ s := by
  obtain ⟨R,hi⟩ := hc.inflate hs h
  have hu : (L^7)^16 ≤ s := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hs.one (by decide : 7*16 ≤ 28002)).trans hs.separation
  rcases le_total R (L^7) with hR|hR
  · have hr : 0 ≤ R := by linarith [hi.largeR]
    exact ⟨R,hi,(pow_le_pow_left₀ hr hR 16).trans hu⟩
  have hl : L ≤ L^7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hs.one (by decide : 1 ≤ 7)
  have hp : 0 < L := hs.pos
  have hr : 64 ≤ L^7 := by linarith [hs.huge]
  have ht := ((Nat.cast_le (α := ℝ)).mpr (peak_upper (n := n) (L := L))).trans
    (hc.max_size hs.toReady)
  have hz := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hR 6)
  have hc' := hi.closed.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl hz) (Nat.cast_nonneg _))
  have hk := (le_mul_of_one_le_left hi.colors.le
    (le_add_of_nonneg_right hs.betaPos.le)).trans hc'
  have hg : 2 ≤ γ*L^7 := by
    linarith only [hs.slack,mul_le_mul_of_nonneg_left hl hs.gamma.le]
  refine ⟨L^7,⟨⟨hi.large,hi.log,hi.colors,hi.minColors,hi.many,hi.le,hr,hs.slow7,
    ht.trans (show 3*L ≤ L^7 by
      have h3 : 3 ≤ L^6 := by
        linarith [hs.huge,show L^1 ≤ L^6 from pow_le_pow_right₀ hs.one (by decide)]
      rw [show (7:ℕ) = 6+1 from rfl,pow_succ]
      exact mul_le_mul_of_nonneg_right h3 hp.le),(pow_le_pow_left₀ (by positivity) hR 2000).trans hi.separate⟩,
    hc',inflated_edges hi.colors.le hr hs.small hg hk,?_⟩,hu⟩
  obtain ⟨_,_,hb,hf⟩ := hc.peak_data hs.toReady
  have hh := (div_le_div_of_nonneg_right hi.le (by positivity : 0 ≤ L^7)).trans hf
  rw [div_eq_inv_mul] at hh
  rw [extras,Nat.cast_sub (Finset.card_le_card hb)]
  linarith only [hh]

theorem Problem.slow_pool (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Vast s γ L β) :
    ∃ R C, Pool s γ L β R G Γ n T B C ∧ R^16 ≤ s := by
  obtain ⟨R,hi,hu⟩ := hc.slow_inflate hs h
  obtain ⟨C,hr,hx⟩ := h.rare_colors hc hs.toRoom
  exact ⟨R,C,⟨hr,hx,hi,Rare.ground h hc hs hr hi⟩,hu⟩

end Papers.Paper01.Coloring
