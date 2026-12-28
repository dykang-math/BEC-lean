module

public import Papers.Paper01.KimLiu.ReserveMatching

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- A row takes an extra vertex in src and gives up a vertex in dst. -/
structure Transfers {W I J : Type} [Fintype W] [Fintype J] (c : W → Option I)
    (d t m a N : ℕ) (f : Option I → ℕ) (src dst : J → Option I) : Prop where
  distinct : ∀ j, src j ≠ dst j
  balance : ∀ i : I, (cell c (some i)).card + (cell dst (some i)).card =
    N + f (some i) + (cell src (some i)).card
  reserve : ∀ i, quota t i = 1 → 0 < (cell src i).card →
    m + (cell src i).card ≤ (cell c i).card
  length : Fintype.card J ≤ 8*((d+1)*a)
  parity : t = 2 → ∀ i, m < (cell c (some i)).card → ∃ j, src j = some i ∧ dst j = none

/-- Include a cancelling pair at every overfull primary cell in the parity case. -/
def extra (t m v u : ℕ) := if t = 2 ∧ m < v then max 1 (v-u) else v-u

def givenUp (t m v u : ℕ) := u + extra t m v u - v

theorem extra_balance (t m v u : ℕ) : v + givenUp t m v u = u + extra t m v u := by
  unfold givenUp extra
  split <;> omega

theorem extra_bound {v u m t : ℕ} (hd : min m v ≤ u) (hp : 0 < extra t m v u) :
    m + extra t m v u ≤ v := by
  unfold extra at *
  split_ifs at * <;> omega




variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
include P F

theorem Profile.factor_size : N ≤ m ∧ m ≤ N + a + 1 := by
  have he := F.order
  have hb := F.small.trans P.scale.step
  have ho := P.scale.order
  have hp := Nat.le_mul_of_pos_left (a+1) (Nat.succ_pos d)
  constructor
  · exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (Nat.succ_pos d)).mp
      (show (d+1)*N < (d+1)*(m+1) by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d+1 by omega)
  rw [add_assoc,mul_add]
  change a + 1 ≤ (d+1)*(a+1) at hp
  omega

theorem Profile.flow_cost (i : I) :
    extra t m (cell c (some i)).card (N+f (some i)) +
    givenUp t m (cell c (some i)).card (N+f (some i)) ≤ 8*a := by
  have hf := (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (some i))).trans
    (F.small.trans P.scale.step)
  have := P.upper i
  have := P.lower i
  have := P.factor_size F
  have := P.scale.chain.1
  unfold givenUp extra
  split <;> omega

theorem Profile.transfer_cost :
    (∑ i, extra t m (cell c (some i)).card (N+f (some i))) +
    (∑ i, givenUp t m (cell c (some i)).card (N+f (some i))) ≤ 8*((d+1)*a) := by
  rw [← Finset.sum_add_distrib]
  apply le_trans (Finset.sum_le_sum fun i _ => P.flow_cost F i)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc, mul_comm _ 8, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right a (by have := P.total; omega))

omit P F [Fintype I] in
theorem cell_card (u : J → Option I) (i : Option I) :
    (cell u i).card = ∑ j, if u j = i then 1 else 0 := by
  rw [cell, Finset.card_filter]
  congr 1
  funext j
  split_ifs <;> rfl

omit P F in
theorem tokens (g : I → ℕ) :
    Fintype.card (Σ i, Fin (g i)) = ∑ i, g i := by simp [Fintype.card_sigma]

omit P F in
theorem tokens_cell (g : I → ℕ) (e : J ≃ Σ i, Fin (g i)) (i : I) :
    (cell (fun j => (e j).1) i).card = g i := by
  rw [cell, Finset.card_filter, Equiv.sum_comp e (fun j => if j.1 = i then 1 else (0:ℕ)),
    Fintype.sum_sigma]
  simp [apply_ite Finset.card]

end Papers.Paper01.KimLiu
