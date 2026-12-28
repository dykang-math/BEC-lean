module

public import Papers.Paper01.KimLiu.WeightedHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- A removable center and the rest of its clique. -/
structure Marked (W : Type) where
  center : W
  rest : Finset W

def Marked.block {W : Type} (b : Marked W) : Finset W := insert b.center b.rest

structure Marked.Ready {W : Type} (b : Marked W) (G : SimpleGraph W)
    (t : ℕ) (S : Finset W) : Prop where
  sub : b.block ⊆ S
  fresh : b.center ∉ b.rest
  clique : G.IsNClique t b.block

/-- Swapping v into this block frees the center for the demands in T. -/
def Marked.Fits {W : Type} (b : Marked W) (G : SimpleGraph W) (v : W) (T : Finset W) :=
  (∀ y ∈ T, G.Adj b.center y) ∧ (∀ x ∈ b.rest, G.Adj v x)

variable {W J : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h l K : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {I : Finset J} {v : J → W} {p : J → ℝ} {x y : W}

theorem weighted_clique (hl : 0 < l) (hm : 4*l ≤ m)
    (hk : S.card ≤ K*l) (hs : (k+2)*m ≤ S.card + 2*l)
    (hd : ∀ x ∈ S, miss G x S ≤ m) (hr : Robust G m (4*l) S)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hv : ∀ i ∈ I, miss G (v i) S ≤ m) :
    ∃ U ⊆ S, G.IsNClique (k+2) U ∧ ∃ J' ⊆ I, (∀ i ∈ J', ∀ x ∈ U, G.Adj (v i) x) ∧
      ∑ i ∈ I, p i ≤ (K:ℝ)^(k+2)*∑ i ∈ J', p i := by
  induction k generalizing S I with
  | zero => exact weighted_edge hl hm hk hs hd hr hp hv
  | succ k ih =>
    rw [show (k+1+2)*m = (k+2)*m + m by ring] at hs
    have hkm : 2*m ≤ (k+2)*m := by rw [add_mul]; omega
    obtain ⟨x,hx,L,hL,hx',hq⟩ := weighted_hit (Finset.card_pos.mp (by omega)) hl hk hp
      (fun i => S.filter (G.Adj (v i))) (fun _ _ => Finset.filter_subset _ _) (by
        intro i hi
        change l ≤ hitsIn G (v i) S
        have := hits_miss G (v i) S
        have := hv i hi
        omega)
    let T := S.filter (G.Adj x)
    have ht : T ⊆ S := Finset.filter_subset _ _
    have hn : (k+2)*m ≤ T.card + 2*l := by
      change _ ≤ hitsIn G x S + _
      have := hits_miss G x S
      have := hd x hx
      omega
    obtain ⟨U,hU,hcl,J',hJ,hu,hu'⟩ := ih ((Finset.card_le_card ht).trans hk) hn
      (fun y hy => (miss_mono G y ht).trans (hd y (ht hy))) (hr.inherit ht le_rfl le_rfl)
      (fun i hi => hp i (hL hi))
      (fun i hi => (miss_mono G (v i) ht).trans (hv i (hL hi)))
    have ha (y) (hy : y ∈ U) : G.Adj x y := (Finset.mem_filter.mp (hU hy)).2
    have hxu : x ∉ U := fun h => (ha x h).ne rfl
    refine ⟨insert x U,Finset.insert_subset hx (hU.trans ht),G.isNClique_iff.mpr ⟨?_,
      by rw [Finset.card_insert_of_notMem hxu,hcl.card_eq]⟩, J', hJ.trans hL,?_,?_⟩
    · rw [Finset.coe_insert]
      exact (G.isNClique_iff.mp hcl).1.insert fun y hy _ => ha y hy
    · intro i hi y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact (Finset.mem_filter.mp (hx' i (hJ hi))).2
      exact hu i hi y h
    rw [show k+1+2 = k+2+1 by omega,pow_succ',mul_assoc]
    exact hq.trans (mul_le_mul_of_nonneg_left hu' (by positivity))

theorem weighted_mark {targets : J → Finset W}
    (ht : 3 ≤ t) (hl : 0 < l) (hm : 4*l ≤ m) (hk : S.card ≤ K*l)
    (hs : t*m ≤ S.card + 2*l) (hSB : S ⊆ B) (hd : ∀ x ∈ B, miss G x S ≤ m) (hr : Robust G m (4*l) S)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hc : ∀ i ∈ I, (targets i).card < t) (v : J → W)
    (hv : ∀ i ∈ I, v i ∈ B ∧ targets i ⊆ B) :
    ∃ b : Marked W, b.Ready G t S ∧ ∃ J' ⊆ I, (∀ i ∈ J', b.Fits G (v i) (targets i)) ∧
      ∑ i ∈ I, p i ≤ (K:ℝ)^t * ∑ i ∈ J', p i := by
  obtain ⟨k,hk'⟩ : ∃ k, t = k+2+1 := ⟨t-3,by omega⟩
  subst t
  rw [add_mul,one_mul] at hs
  obtain ⟨x,hx,L,hL,hx',hq⟩ := weighted_hit (Finset.card_pos.mp (by omega)) hl hk hp
    (fun i => commonIn G (targets i) S) (fun _ _ _ h => (mem_commonIn.mp h).1) (by
      intro i hi
      have := common_lower_uniform G (U := targets i) (S := S) fun x hx => hd x ((hv i hi).2 hx)
      have := Nat.mul_le_mul_right m (show (targets i).card ≤ k+2 by have := hc i hi; omega)
      omega)
  let T := S.filter (G.Adj x)
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hn : (k+2)*m ≤ T.card + 2*l := by
    change _ ≤ hitsIn G x S + _
    have := hits_miss G x S
    have := hd x (hSB hx)
    omega
  obtain ⟨U,hU,hcl,J',hJ,hu,hu'⟩ := weighted_clique (v := v) hl hm
    ((Finset.card_le_card hsub).trans hk) hn (fun y hy => (miss_mono G y hsub).trans (hd y (hSB (hsub hy))))
    (hr.inherit hsub le_rfl le_rfl) (fun i hi => hp i (hL hi))
    (fun i hi => (miss_mono G (v i) hsub).trans (hd _ (hv _ (hL hi)).1))
  have ha (y) (hy : y ∈ U) : G.Adj x y := (Finset.mem_filter.mp (hU hy)).2
  have hxu : x ∉ U := fun h => (ha x h).ne rfl
  refine ⟨⟨x,U⟩,⟨Finset.insert_subset hx (hU.trans hsub),hxu,?_⟩,J',hJ.trans hL,
    fun i hi => ⟨(mem_commonIn.mp (hx' i (hJ hi))).2,hu i hi⟩,?_⟩
  · change G.IsNClique _ (insert x U)
    refine G.isNClique_iff.mpr ⟨?_,by rw [Finset.card_insert_of_notMem hxu,hcl.card_eq]⟩
    rw [Finset.coe_insert]
    exact (G.isNClique_iff.mp hcl).1.insert fun y hy _ => ha y hy
  rw [pow_succ',mul_assoc]
  exact hq.trans (mul_le_mul_of_nonneg_left hu' (by positivity))

end Papers.Paper01.KimLiu
