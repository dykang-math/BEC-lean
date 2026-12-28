module

public import Papers.Paper01.KimLiu.CliqueObjective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {W J : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h l K : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {I : Finset J} {v : J → W} {p : J → ℝ} {x y : W}

variable {Q : Finset (Marked W)} {b' : Marked W} {ρ γ : ℝ}

/-- Enough space to choose n marked cliques while tracking all the
    nonneighbor counts and all the possible exchanges. -/
structure Capacity (G : SimpleGraph W) [DecidableRel G.Adj] (B : Finset W)
    (t m l R n : ℕ) (ρ : ℝ) : Prop where
  order : 3 ≤ t
  pos : 0 < l
  tiny : 4*l ≤ m
  scale : m ≤ R*l
  perturb : 0 < ρ
  upper : ρ ≤ 1
  size : B.card ≤ t*m
  enough : t*m + t*n ≤ B.card + l
  cost : ((t*n:ℕ):ℝ) ≤ m*ρ
  degree : ∀ x ∈ B, miss G x B ≤ m
  robust : Robust G m (4*l) B

variable (cap : Capacity G B t m l R n ρ)
include cap

theorem Capacity.rule : Greedy.Rule (Fleet G B t) n (checks B t)
    (requestLevel G B m ρ (centerRate t R (t*R))) (service G) ρ ((t:ℝ)+3) := by
  intro Q fq hn P hp
  let S := B \ taken Q
  have hsub : S ⊆ B := Finset.sdiff_subset
  have ht : 0 < t := lt_of_lt_of_le (by decide) cap.order
  have hm : 0 < m := by have := cap.pos; have := cap.tiny; omega
  have hr : 0 < R := Nat.pos_of_mul_pos_right (hm.trans_le cap.scale)
  have hsize : (taken Q).card ≤ t*n := fq.size.le.trans (Nat.mul_le_mul_left _ hn.le)
  have hs : t*m ≤ S.card + l := by
    have hcard : S.card + (taken Q).card = B.card := Finset.card_sdiff_add_card_eq_card fq.subset
    have := cap.enough
    omega
  have hc : S.card ≤ t*m := (Finset.card_le_card hsub).trans cap.size
  have h₁ (x) (_ : x ∈ S) : 0 ≤ prize G B P x := Finset.sum_nonneg fun y hy => by
    split
    · exact hp _ (Finset.inl_mem_disjSum.mpr hy)
    exact le_rfl
  obtain ⟨b,hb,hw⟩ := marked_reward (v := Prod.fst) (targets := Prod.snd) cap.order cap.pos
    cap.tiny cap.scale hs hc hsub (fun y hy => (miss_mono G y hsub).trans (cap.degree y hy))
    (cap.robust.inherit hsub le_rfl le_rfl) h₁
    (fun j hj => hp _ (Finset.inr_mem_disjSum.mpr (show j ∈ requests B t from hj)))
    (fun j hj => (mem_requests.mp hj).2.2)
    (fun j hj => ⟨(mem_requests.mp hj).1,(mem_requests.mp hj).2.1⟩)
  obtain ⟨hn',fq'⟩ := fq.enlarge ht hb
  refine ⟨b,hn',fq',service_range cap.perturb.le cap.upper
    (centerRate_pos _ _ (Nat.mul_pos ht hr)).le (centerRate_le hr ht) hm cap.degree hb,?_⟩
  rw [request_sum]
  apply le_trans (request_total hp hsub hm _ G) hw
  apply le_trans _ cap.cost
  have hle : B \ S ⊆ taken Q := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
    exact Classical.byContradiction fun h => h₂ (Finset.mem_sdiff.mpr ⟨h₁,h⟩)
  exact_mod_cast (Finset.card_le_card hle).trans hsize

theorem Capacity.choose (hsize : ((checks B t).card:ℝ) ≤ Real.exp (ρ/((t:ℝ)+3)^2 * (n*ρ))) :
    ∃ Q, Fleet G B t Q ∧ Q.card = n ∧
      (∀ y ∈ B, (n:ℝ)*((miss G y B:ℝ)/m-3*ρ) ≤ miss G y (taken Q)) ∧
      ∀ v ∈ B, ∀ T ⊆ B, T.card < t →
        (n:ℝ)*(centerRate t R (t*R)-2*ρ) ≤ (Q.filter fun b => b.Fits G v T).card := by
  have ht : ρ ≤ (t:ℝ)+3 := by linarith [cap.upper, Nat.cast_nonneg (α := ℝ) t]
  obtain ⟨Q,fq,he,h⟩ := cap.rule.simultaneous ⟨by simp,by simp⟩ cap.perturb ht hsize
  refine ⟨Q,fq,he,fun y hy => ?_,fun y hy T hT ht => ?_⟩
  · have hh := h _ (Finset.inl_mem_disjSum.mpr hy)
    simp only [requestLevel,service] at hh
    rw [fq.missing,Nat.cast_sum]
    linarith only [hh]
  · have hh := h _ (Finset.inr_mem_disjSum.mpr (mem_requests.mpr ⟨hy,hT,ht⟩))
    simp only [requestLevel,service] at hh
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh

end Papers.Paper01.KimLiu
