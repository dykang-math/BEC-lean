module

public import Papers.Paper01.Coloring.PairHits
public import Papers.Shared.Combinatorics.ReserveInside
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


open Papers.Shared.PermutationStats

variable {S Z : Finset H} {A D a : ℝ}

variable {p r j q : ℕ} {X₀ : Finset H} {D₀ : Fin j → Finset H}
  {u : V → ℕ} {v : H × H → ℕ}

open Papers.Shared.Reserve

def unusedPool (W : Finset H) (D : J → Finset H) := W \ Finset.univ.biUnion D

def openSeat (P : SimpleGraph H) [DecidableRel P.Adj] (S Y : Finset H) :=
  S \ Y.biUnion (zone P)

theorem mem_openSeat {x : H} :
    x ∈ openSeat P S X₀ ↔ x ∈ S ∧ ∀ y ∈ X₀, y ∉ zone P x := by
  simp only [openSeat,Finset.mem_sdiff,Finset.mem_biUnion,not_exists,not_and]
  exact and_congr_right fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => not_congr zone_comm

omit [Fintype H] [DecidableRel P.Adj] in
theorem Draft.unused (h : Draft s K P W w m D₀) :
    (unusedPool W D₀).card + m*j = W.card := by
  obtain ⟨hc,hs⟩ := h.toGroups.total
  rw [Fintype.card_fin] at hc
  rw [unusedPool,← hc,Finset.card_sdiff_add_card_eq_card hs]

theorem Ground.enough_seats (h : Ground s K P W w ℓ k R)
    (hq : Quotas k p r R) (hl : 3 ≤ ℓ) {D : Fin p → Finset H}
    (hd : Draft s K P W w (ℓ-1) D) (i : Fin p) :
    p ≤ (openSeat P (unusedPool W D) (D i)).card := by
  let b := (1+(R^6)⁻¹)*k
  have hsize : ℓ*k ≤ (unusedPool W D).card + ℓ*p := by
    rw [← h.pool,← hd.unused]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right p (Nat.sub_le ..)) _
  have ha := hq.available h.length hl hsize
  have hz : (((D i).biUnion (zone P)).card:ℝ) ≤ ((ℓ-1:ℕ):ℝ)*b := by
    apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum]
    apply le_trans (Finset.sum_le_sum (g := fun _ => b) (fun x _ => ?_))
    · rw [Finset.sum_const,nsmul_eq_mul,hd.size]
    rw [card_zone,Nat.cast_add,Nat.cast_one]
    exact h.closed x
  have hb := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card_sdiff_add_card
    (s := unusedPool W D) (t := (D i).biUnion (zone P)))
  rw [Nat.cast_add] at hb
  have hu := (hq.facts hl h.length).2.2.2.1
  have he : 2*(p:ℝ) ≤ k := by exact_mod_cast hu
  have ht := mul_le_mul_of_nonneg_right h.toSizeData.scale_pairs.2.2.1
    (Nat.cast_nonneg (α := ℝ) k)
  apply Nat.cast_le (α := ℝ) |>.mp
  unfold b at hz
  unfold openSeat
  linarith only [he,hz,ha,hb,ht,Nat.cast_nonneg (α := ℝ) k]

theorem seats_overlap {D : Fin p → Finset H} (hp : ∀ z, q < pairCount P D z)
    {x y : H} (hx : x ∈ S) (hy : y ∈ S) :
    q < (Finset.univ.filter fun i => x ∈ openSeat P S (D i) ∧ y ∈ openSeat P S (D i)).card := by
  refine (hp (x,y)).trans_le (Finset.card_le_card ?_)
  intro i hi
  have hh := Finset.disjoint_left.mp (show Disjoint (D i) (zone P x ∪ zone P y)
    from (Finset.mem_filter.mp hi).2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    mem_openSeat.mpr ⟨hx,fun z hz h => hh hz (Finset.mem_union_left _ h)⟩,
    mem_openSeat.mpr ⟨hy,fun z hz h => hh hz (Finset.mem_union_right _ h)⟩⟩

end Papers.Paper01.Coloring
