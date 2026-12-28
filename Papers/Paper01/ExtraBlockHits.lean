module

public import Papers.Paper01.ResidualHitTail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P J X V : Type*} [Fintype P] [Fintype X] [Fintype V]
  {q κ κ' N : ℝ} (D : Partition P J q)

/-- The original neighborhoods are used on the side without lists. -/
def rowTargets (G : SimpleGraph X) [DecidableRel G.Adj] (extra : ExtraEdges X V) :
    X → Finset X :=
  match extra with
  | .inl E => E
  | .inr _ => fun x => G.neighborFinset x

def colTargets (F : SimpleGraph V) [DecidableRel F.Adj] (extra : ExtraEdges X V) :
    V → Finset V :=
  match extra with
  | .inl _ => fun v => F.neighborFinset v
  | .inr E => E

def targets (L : X → Finset X) (U : Finset X) := U.biUnion L

def reached (σ : P ≃ X) (L : X → Finset X) (j : J) : Finset J :=
  ((targets L ((D.cell j).image σ)).image fun x => D.slot (σ.symm x)).erase j

def region (σ : P ≃ X) (L : X → Finset X) (j : J) : Finset P :=
  (reached D σ L j).biUnion D.cell

def common (σ : P ≃ X) (τ : P ≃ V) (L : X → Finset X) (L' : V → Finset V)
    (j : J) : Finset J :=
  reached D σ L j ∩ reached D τ L' j

variable {σ : P ≃ X} {τ : P ≃ V} {L : X → Finset X} {L' : V → Finset V}
  {j k : J}

omit [Fintype X] in
theorem mem_reached :
    k ∈ reached D σ L j ↔ k ≠ j ∧
      ((D.cell k).image σ ∩ targets L ((D.cell j).image σ)).Nonempty := by
  rw [reached, Finset.mem_erase]
  apply and_congr_right
  intro _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨y,Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨σ.symm y,(cell_iff D _ _).mpr he,
      σ.apply_symm_apply y⟩,hy⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨hm,he⟩ := Finset.mem_inter.mp hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨σ p,he,by rw [σ.symm_apply_apply]; exact (cell_iff D _ _).mp hp⟩

omit [Fintype X] in
theorem region_disjoint (σ : P ≃ X) (L : X → Finset X) (j : J) :
    Disjoint (region D σ L j) (D.cell j) := by
  apply Finset.disjoint_left.mpr
  intro p hp hj
  obtain ⟨k,hk,hm⟩ := Finset.mem_biUnion.mp hp
  exact ((mem_reached D).mp hk).1 (((cell_iff D _ _).mp hm).symm.trans ((cell_iff D _ _).mp hj))

omit [Fintype X] [Fintype V] in
theorem common_le_hits (σ : P ≃ X) (τ : P ≃ V) (L : X → Finset X) (L' : V → Finset V)
    (j : J) :
    (common D σ τ L L' j).card ≤
      (targets L' ((D.cell j).image τ) ∩ (region D σ L j).image τ).card := by
  let f := fun y : V => D.slot (τ.symm y)
  apply le_trans _ (Finset.card_image_le (f := f))
  apply Finset.card_le_card
  intro k hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hk
  obtain ⟨y,hy⟩ := ((mem_reached D).mp h₂).2
  obtain ⟨hm,ht⟩ := Finset.mem_inter.mp hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
  have he : p ∈ region D σ L j := Finset.mem_biUnion.mpr ⟨k,h₁,hp⟩
  exact Finset.mem_image.mpr ⟨τ p,Finset.mem_inter.mpr ⟨ht,Finset.mem_image_of_mem _ he⟩,
    by unfold f; rw [τ.symm_apply_apply]; exact (cell_iff D _ _).mp hp⟩

omit [Fintype X] in
theorem targets_card (σ : P ≃ X) (j : J) (hκ : 0 ≤ κ)
    (hl : ∀ x, ((L x).card : ℝ) ≤ κ) :
    ((targets L ((D.cell j).image σ)).card : ℝ) ≤ blockCap q * κ := by
  apply (card_biUnion_real _ _ (fun x _ => hl x)).trans
  rw [Finset.card_image_of_injective _ σ.injective]
  exact mul_le_mul_of_nonneg_right (D.bounds j).2 hκ

omit [Fintype X] in
theorem region_card (σ : P ≃ X) (j : J) (hκ : 0 ≤ κ)
    (hl : ∀ x, ((L x).card : ℝ) ≤ κ) :
    ((region D σ L j).card : ℝ) ≤ (blockCap q : ℝ) ^ 2 * κ := by
  have hh : ((reached D σ L j).card : ℝ) ≤ blockCap q * κ :=
    (Nat.cast_le.mpr (Finset.card_erase_le.trans Finset.card_image_le)).trans
      (targets_card D σ j hκ hl)
  apply (card_biUnion_real _ _ (fun i _ => (D.bounds i).2)).trans
  exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans_eq (by ring)

omit [Fintype X] [Fintype V] in
theorem hit_product (h : Scale q (Fintype.card P)) (σ : P ≃ X) (τ : P ≃ V) (j : J)
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hl : ∀ x, ((L x).card : ℝ) ≤ κ)
    (hl' : ∀ v, ((L' v).card : ℝ) ≤ κ')
    (hp : κ * κ' ≤ 2 * q ^ 1000 * Fintype.card P) :
    ((region D σ L j).card : ℝ) * (targets L' ((D.cell j).image τ)).card ≤
      1024 * Fintype.card P := by
  apply (mul_le_mul (region_card D σ j hκ hl) (targets_card D τ j hκ' hl')
    (Nat.cast_nonneg _) (by positivity)).trans
  rw [show (blockCap q : ℝ) ^ 2 * κ * (blockCap q * κ') =
    (blockCap q : ℝ) ^ 3 * (κ * κ') by ring]
  apply (mul_le_mul_of_nonneg_left hp (by positivity)).trans
  rw [show (blockCap q : ℝ) ^ 3 * (2 * q ^ 1000 * Fintype.card P) =
    (2 * ((blockCap q : ℝ) ^ 3 * q ^ 1000)) * Fintype.card P by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [h.cap_power (i:=3) (e:=1000) (by decide)]) h.pos.le

variable {G : SimpleGraph X} {F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
  {B B' s : ℝ} {d n : ℕ} {extra : ExtraEdges X V}
  {T S : Finset P}

theorem targets_bounds (hz : GraphZ1 d n s q B B' G F) (he : GraphZ4 q B B' extra)
    (hq : 0 < q) (hu : q ≤ 1 / 2) :
    ∃ κ κ' : ℝ, 0 ≤ κ ∧ 0 ≤ κ' ∧
      (∀ x, ((rowTargets G extra x).card : ℝ) ≤ κ) ∧
      (∀ v, ((colTargets F extra v).card : ℝ) ≤ κ') ∧ κ * κ' ≤ 2 * q ^ 1000 * n := by
  obtain ⟨hb,hb',_⟩ := z1_range hz hq hu
  have hm := mul_le_mul_of_nonneg_left (scale_of_z1 hz hq hu).2 (pow_nonneg hq.le 1000)
  cases extra with
  | inl E =>
    change ExtraEdgeBounds q B E at he
    refine ⟨q ^ 1000 * B,B',by positivity,hb'.le,fun x => (he.1 x).2,?_,by linarith⟩
    intro v
    rw [colTargets, F.card_neighborFinset_eq_degree]
    exact (Nat.cast_le.mpr (F.degree_le_maxDegree _)).trans hz.2.1
  | inr E =>
    change ExtraEdgeBounds q B' E at he
    refine ⟨B,q ^ 1000 * B',hb.le,by positivity,?_,fun v => (he.1 v).2,by linarith⟩
    intro x
    rw [rowTargets, G.card_neighborFinset_eq_degree]
    exact (Nat.cast_le.mpr (G.degree_le_maxDegree _)).trans hz.1

theorem targets_edges (G : SimpleGraph X) (F : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel F.Adj] (he : GraphZ4 q B B' extra) :
    (∀ x y, y ∈ rowTargets G extra x → (rowGraph G extra).Adj x y) ∧
    (∀ v w, w ∈ colTargets F extra v → (colGraph F extra).Adj v w) := by
  cases extra with
  | inl E =>
    change ExtraEdgeBounds q B E at he
    exact ⟨fun x _ h => Shared.adj_of_listed (he.1 x).1 h,
      fun v w h => Shared.le_addListedEdges _ _ ((F.mem_neighborFinset v w).mp h)⟩
  | inr E =>
    change ExtraEdgeBounds q B' E at he
    exact ⟨fun x y h => Shared.le_addListedEdges _ _ ((G.mem_neighborFinset x y).mp h),
      fun v _ h => Shared.adj_of_listed (he.1 v).1 h⟩

def j6Failure (D : Partition P J q) (G : SimpleGraph X) (F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj] (extra : ExtraEdges X V) (j : J) :
    Set ((P ≃ X) × (P ≃ V)) :=
  {z | ((common D z.1 z.2 (rowTargets G extra) (colTargets F extra) j).card : ℝ) >
    (q ^ 10)⁻¹}

/-- The row prescription may be arbitrary. Only the residual column draw needs a tail bound. -/
theorem j6_block (hz : GraphZ1 d (Fintype.card P) s q B B' G F)
    (he : GraphZ4 q B B' extra) (hq : 0 < q) (hu : q ≤ 1 / 1024)
    (T : Finset P) (σ : P ≃ X) (τ : P ≃ V) (hs : S.card ≤ 3) (j : J) :
    (given (prescription T σ ×ˢ prescription S τ)).real (j6Failure D G F extra j) ≤ rate q := by
  have hu' : q ≤ 1 / 2 := by linarith
  have h := (scale_of_z1 hz hq hu').1
  obtain ⟨κ,κ',hk,hk',hl,hl',hp⟩ := targets_bounds hz he hq hu'
  apply given_product_le (prescription_nonempty _ _) (prescription_nonempty _ _)
  intro ρ _
  apply le_trans _ (revealed_hit_tail h hu (D.upper j)
    (region_disjoint D ρ (rowTargets G extra) j) (targets (colTargets F extra))
    (fun π => hit_product D h ρ π j hk hk' hl hl' hp) τ
    ((Nat.le_succ _).trans (room_for_one hq hu' hs)))
  apply given_mono_on (prescription_nonempty _ _)
  intro π _ hπ
  change (q ^ 10)⁻¹ < ((common D ρ π (rowTargets G extra) (colTargets F extra) j).card : ℝ) at hπ
  exact lt_of_lt_of_le hπ (Nat.cast_le.mpr (common_le_hits D ρ π (rowTargets G extra) (colTargets F extra) j))

end Papers.Paper01.Blocks
