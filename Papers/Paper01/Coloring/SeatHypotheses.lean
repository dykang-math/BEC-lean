module

public import Papers.Paper01.Coloring.SeatCapacity
public import Papers.Paper01.Coloring.SeatPlacement
public import Papers.Paper01.Basic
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

theorem Problem.seat_forbid (h : Problem s γ β G Γ n T B) (hs : Ready s L β)
    (hb : Boost s γ β q L) (he : Fintype.card I*m = (Fintype.card V:ℝ))
    (hm : 0 < m) (ht : (topSize n:ℝ) ≤ (1+q/20)*m) :
    ForbiddenBounds (Fintype.card V) (γ/8) (γ/8) (seatsForbidden n B) := by
  have hx : (topSize n:ℝ) ≤ 2*m := by
    have hq : q ≤ 1 := by linarith [hb.le,hb.small]
    linarith only [ht,hm,mul_le_mul_of_nonneg_right hq hm.le]
  rw [ForbiddenBounds,← hb.base]
  constructor
  · intro x
    change ((col B x.1).card:ℝ) ≤ _
    exact (h.atColor x.1).trans (by
      linarith only [mul_le_mul_of_nonneg_right hb.beta (Nat.cast_nonneg (Fintype.card V)),
        mul_nonneg hb.pos.le (Nat.cast_nonneg (Fintype.card V))])
  intro x
  apply (cover_size (bench n) (T := row B x) (l := (topSize n:ℝ))
    (fun z hz => ⟨z.1,mem_row.mpr (Finset.mem_filter.mp hz).2,mem_bench.mpr rfl⟩)
    (fun i _ => by rw [bench_card]; exact Nat.cast_le.mpr (size_le_top n i))).trans
  have hv := (h.atVertex x).trans (mul_le_mul_of_nonneg_left (min_le_left ..) hs.betaPos.le)
  have hg := hv.trans (mul_le_mul_of_nonneg_right hb.beta (Nat.cast_nonneg _))
  apply (mul_le_mul hg hx (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hg)).trans
  rw [← he]
  linarith only [mul_nonneg hb.pos.le (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) hm.le)]

theorem Problem.seat_z2 (h : Problem s γ β G Γ n T B)
    (hb : Boost s γ β q L) (he : Fintype.card I*m = (Fintype.card V:ℝ))
    (hp : (0:ℝ) < Fintype.card V) (ht : (topSize n:ℝ) ≤ (1+q/20)*m) :
    GraphZ2 (Fintype.card V) (γ/8) (γ/8) G (clubs n) := by
  have hclub : ((clubs n).maxDegree:ℝ)^2 ≤ ((1+q/20)*m)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _)
      (((Nat.cast_le (α := ℝ)).mpr clubs_bound).trans ht) _
  have hu := hb.triangle he
  constructor
  · exact fun x => (mul_le_mul (h.triangles x) ((averageT_le_maxDegree_sq _).trans hclub)
      (averageT_nonneg _) (mul_nonneg (sub_nonneg.mpr hb.small) (sq_nonneg _))).trans hu
  intro v
  rw [mul_comm]
  have hc := ((Nat.cast_le (α := ℝ)).mpr (t_le_maxDegree_sq (clubs n) v))
  rw [Nat.cast_pow] at hc
  refine (mul_le_mul ?_ (hc.trans hclub) (Nat.cast_nonneg _) (mul_nonneg
    (sub_nonneg.mpr hb.small) (sq_nonneg _))).trans hu
  rw [averageT,div_le_iff₀ hp]
  exact (Finset.sum_le_sum (fun x _ => h.triangles x)).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm])

theorem Problem.seat_degree (h : Problem s γ β G Γ n T B)
    (hb : Boost s γ β q L) (hp : 0 < Fintype.card V) :
    (G.maxDegree:ℝ) ≤ (1+q/20)*Fintype.card I := by
  have : Nonempty V := Fintype.card_pos_iff.mp hp
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  rw [hx]
  have ht : β ≤ q/20 := by linarith [hb.pos,hb.beta]
  exact (le_add_of_nonneg_right zero_le_one).trans ((h.closed x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))

end Papers.Paper01.Coloring
