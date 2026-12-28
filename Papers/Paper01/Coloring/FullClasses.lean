module

public import Papers.Paper01.Coloring.RatioSlack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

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

theorem Ground.initial_ratios (h : Ground s K P W w ℓ k R)
    (hc : Quotas k p r R) (S : Finset H) (i : Gauge w) :
    ratio P w (k-p+r:ℕ) S i + (R^10)⁻¹ ≤ limit w R i := by
  let q := k-p+r
  have hr := h.largeR
  have hp : 0 < R := by linarith
  obtain ⟨ht,hh,hu⟩ := quota_gaps hr
  obtain ⟨hd,he⟩ := hc.denominators (q := q) rfl
  have hq : (4:ℝ) ≤ q := (quota_large hr (hc.last.trans
    (Nat.cast_le.mpr (by unfold q; omega : r ≤ q)))).1
  have hz : 0 < (q:ℝ) := by linarith
  have h0 : 0 ≤ (R^10)⁻¹ := by positivity
  have hf (Z : Finset H) (hZ : (Z.card:ℝ) ≤ 3*k) :
      setRatio q S Z + (R^10)⁻¹ ≤ 4 :=
    ratio_slack h0 le_rfl (by norm_num : (0:ℝ) ≤ 3) (by linarith)
      (Nat.cast_nonneg _) ((Nat.cast_le.mpr
        (Finset.card_le_card Finset.inter_subset_right)).trans hZ) hd hz
  rcases i with Z|x|x|x
  · exact hf _ (h.tests Z Z.property)
  · exact hf _ (h.neighbors x)
  · change setRatio q S (zone P x)+(R^10)⁻¹ ≤ 1+2/R^6
    have hx : ((S ∩ zone P x).card:ℝ) ≤ (1+(R^6)⁻¹)*k := by
      apply le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
      rw [card_zone,Nat.cast_add,Nat.cast_one]
      exact h.closed x
    rw [div_eq_mul_inv]
    exact ratio_slack h0 (by linarith) (by positivity) (by linarith) (Nat.cast_nonneg _) hx hd hz
  change nearRatio P q S x+(R^10)⁻¹ ≤ 1-1/(2*R)
  have hx : (localCount P S x:ℝ) ≤ (1-R⁻¹)*(k:ℝ)^2 := by
    have hc := localCount_mono (G := P) (Finset.subset_univ S) x
    rw [localCount_full] at hc
    exact (Nat.cast_le.mpr hc).trans (h.tri x)
  have hy : R⁻¹ = 2*(1/(2*R)) := by field_simp
  exact ratio_slack h0 (by linarith) (by linarith) (by linarith) (sq_nonneg _)
    hx he (by have : 0 < (q:ℝ)-1 := by linarith
              positivity)

theorem Ground.main_start (h : Ground s K P W w ℓ k R)
    (hc : Quotas k p r R) (S : Finset H) :
    cost P w R k (k-p+r:ℕ) (k-p) S < 1/2 :=
  h.toSizeData.initial_potential h.gauges fun i =>
    initial_cost_margin h.largeR (Nat.sub_le _ _) (h.initial_ratios hc S i)

/-- Full classes on the post-reserve pool with an unassigned remainder. -/
theorem Ground.full_draws (h : Ground s K P W w ℓ k R)
    (hu : R^16 ≤ s) (hc : Quotas k p r R) (hl : 3 ≤ ℓ)
    (hn : S.card = ℓ*(k-p+r)) :
    ∃ D : Fin (k-p) → Finset H, Draft s K P S w ℓ D ∧
      (∀ x, (halfCount s w D x:ℝ) ≤ (s^8)⁻¹*K) ∧
      (unusedPool S D).card = ℓ*r := by
  have hr := risk_start h.large h.log (h.budget ℓ le_rfl).order
    ((Nat.cast_le.mpr (Nat.sub_le k p)).trans h.le)
  obtain ⟨D,hd,hx⟩ := h.main_sequence (u := fun _ => 0) hu hc hl hn
    (by linarith only [hr,h.main_start hc S])
  refine ⟨D,hd,fun x => by simpa only [zero_add] using hx x,?_⟩
  have he := hd.unused
  rw [hn,Nat.mul_add] at he
  omega

end Papers.Paper01.Coloring
