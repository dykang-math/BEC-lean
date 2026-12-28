module

public import Papers.Paper01.Coloring.GaugeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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


open Papers.Shared.PermutationStats

variable {S Z : Finset H} {A D a : ℝ}

open Blocks
variable {Q : ℝ} {b : ℕ → ℝ} {μ : Law (Fin ℓ → H)} {p q r j : ℕ}

  {u : V → ℕ}

theorem Ground.main_step (h : Ground s K P W w ℓ k R)
    (hu : R^16 ≤ s) (hc : Quotas k p r R) (hl : 3 ≤ ℓ)
    (hr : r ≤ q) (hn : S.card = ℓ*q)
    (h0 : risk s K (j+1) u + cost P w R k q (j+1) S < 1) :
    ∃ y : Fin ℓ → H, Clean P S y ∧ w.passes s K y ∧
      risk s K j (tally u (w.failures s y)) +
        cost P w R k ((q:ℝ)-1) j (survivors S y) < 1 := by
  have hq := hc.last.trans (Nat.cast_le.mpr hr)
  have ht := (quota_large h.largeR hq).1
  have hpos : (0:ℝ) < q := by linarith
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (by have := h.toSizeData.scale_pairs.1; omega)
  have hx : cost P w R k q (j+1) S < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (potential_nonneg ..)) h0
  have hL := cost_under h.largeR hk hx
  obtain ⟨μ,hf⟩ := hL.draw h.largeR hq hl h.length hn
  have ha := h.cost_step (j := j) hu hc (Nat.cast_le.mpr hr) (by rw [hn,Nat.cast_mul]) hf
  obtain ⟨y,hy,hp,hnew⟩ := (controlled_fair hpos hf).manage (h.budget ℓ le_rfl)
    (hL.light hpos) h.large h.log u (fun _ => potential_nonneg ..) ha h0
  exact ⟨y,hf.clean y hy,hp,hnew⟩

/-- All full draws are taken without a rejection step. The lower endpoint r
is counted in the pool size, not in the number of remaining draws. -/
theorem Ground.main_sequence (h : Ground s K P W w ℓ k R)
    (hu : R^16 ≤ s) (hc : Quotas k p r R) (hl : 3 ≤ ℓ)
    (hn : S.card = ℓ*(j+r))
    (h0 : risk s K j u + cost P w R k (j+r : ℕ) j S < 1) :
    ∃ D : Fin j → Finset H, Draft s K P S w ℓ D ∧
      ∀ x, ((u x + halfCount s w D x:ℕ):ℝ) ≤ (s^8)⁻¹*K := by
  induction j generalizing S u with
  | zero =>
    refine ⟨_,draft_nil P S w s K ℓ,fun x => ?_⟩
    have hr : risk s K 0 u < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (potential_nonneg ..)) h0
    simpa [halfCount] using risk_clear h.large h.colors.le hr x
  | succ j ih =>
    obtain ⟨y,hy,hp,hnew⟩ := h.main_step hu hc hl (by omega) hn h0
    have he : (survivors S y).card = ℓ*(j+r) := by
      have hh := hy.survivors_size
      rw [show j+1+r = j+r+1 by omega,Nat.mul_succ] at hn
      omega
    rw [show ((j+1+r:ℕ):ℝ)-1 = (j+r:ℕ) by push_cast; ring] at hnew
    obtain ⟨D,hD,hx⟩ := ih he hnew
    exact ⟨_,hD.add_draw hy hp,fun x => by rw [half_step]; exact hx x⟩

end Papers.Paper01.Coloring
