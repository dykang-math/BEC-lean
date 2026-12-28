module

public import Papers.Paper01.Coloring.ReserveQuotas
public import Papers.Paper01.Coloring.LastPair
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

variable {p r : ℕ}

/-- A single law handles all pairs, including x = y, regardless of whether
the endpoints themselves are still available. -/
theorem Ground.reserve_draw (h : Ground s K P W w ℓ k R)
    (hq : Quotas k p r R) (hl : 3 ≤ ℓ) (hS : S ⊆ W) (hw : ℓ*k ≤ S.card + ℓ*p) :
    ∃ q : Law (Fin (ℓ-1) → H), Valid P S (fun j => 4/((j:ℝ)*k)) q ∧
      ∀ x y : H, 4*(R^7)⁻¹ ≤ q.prob (skips (zone P x ∪ zone P y)) := by
  let D := (1+(R^6)⁻¹)*k
  let A := (1-R⁻¹/4)*k
  have hr := h.largeR
  have hp : 0 < R := by linarith
  have hh := h.toSizeData.scale_pairs
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (by have := hh.1; omega)
  have hD : (k:ℝ) ≤ D :=
    le_mul_of_one_le_left hk.le (le_add_of_nonneg_right (by positivity))
  have hA : 0 ≤ A := mul_nonneg (by linarith [hh.2.2.1]) hk.le
  have hz (x) : ((zone P x).card:ℝ) ≤ D := by
    rw [card_zone,Nat.cast_add,Nat.cast_one]
    exact h.closed x
  obtain ⟨m,hem⟩ := Nat.exists_eq_add_of_le hl
  have hm : ℓ-1 = m+2 := by omega
  have hx := hq.available h.length hl hw
  rw [hm,Nat.cast_add,Nat.cast_ofNat] at hx
  have hu (Z : Finset H) (hZ : Z ⊆ S) : (Z.card:ℝ) ≤ R*k := by
    apply le_trans (Nat.cast_le.mpr (Finset.card_le_card (hZ.trans hS)))
    rw [h.pool,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right h.length hk.le
  rw [hm]
  obtain ⟨q,hv,ht⟩ := greedy_avoid (G := P) (m := m) (a := 1/(8*R^3))
    hk hD (by positivity) hA (fun x _ => hz x) hx
    (fun Z hZ hzz => h.toAfterClique.last_two h.toSizeData (hu Z hZ) hzz (hk.le.trans hD))
  refine ⟨q,hv,fun x y => ?_⟩
  have hxy : ((zone P x ∪ zone P y).card:ℝ) ≤ 2*D := by
    have hc := (Nat.cast_le (α := ℝ)).mpr (Finset.card_union_le (zone P x) (zone P y))
    rw [Nat.cast_add] at hc
    linarith only [hz x,hz y,hc]
  refine le_trans ?_ (ht _ hxy)
  have hmr : (m:ℝ)+1 ≤ R := by
    apply le_trans _ h.length
    exact_mod_cast (show m+1 ≤ ℓ by omega)
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hmr 3))
  field_simp
  linarith

theorem Ground.reserve_light (h : Ground s K P W w ℓ k R) (S : Finset H) :
    Light w S k := by
  constructor
  · intro Z hZ
    exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
      (by linarith only [h.tests Z hZ,Nat.cast_nonneg (α := ℝ) k])
  intro x
  exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
    (by linarith only [h.neighbors x,Nat.cast_nonneg (α := ℝ) k])

end Papers.Paper01.Coloring
