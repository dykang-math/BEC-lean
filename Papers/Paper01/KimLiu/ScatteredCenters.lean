module

public import Papers.Paper01.KimLiu.SeedBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V} [DecidableRel H.Adj]
  {R : SimpleGraph I} {X S A P Y U T D : Finset V} {i : I} {x y z u v : V}
  {d m k r h t n : ℕ} {δ e : ℝ} {key : V → V} {f : V → I}

/-- Closed radius-two neighborhoods of different centers are disjoint. -/
structure Scattered (H : SimpleGraph V) [DecidableRel H.Adj] (S P : Finset V)
    (d : ℕ) : Prop where
  flex : P ⊆ KimLiu.flex d H
  away : ∀ x ∈ P, x ∉ reach H S 3
  apart : ∀ x ∈ P, ∀ y ∈ P, y ∈ reach H {x} 4 → y = x

theorem scattered_centers (hd : H.maxDegree ≤ d)
    (hs : S.card*(d+1)^3 + t*(d+1)^4 ≤ (flex d H).card) :
    ∃ P, P.card = t ∧ Scattered H S P d := by
  induction t with
  | zero => exact ⟨∅,rfl,by constructor <;> simp⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨P,hp,hP⟩ := ih (by omega)
    have hlt : (reach H S 3 ∪ reach H P 4).card < (flex d H).card := by
      apply lt_of_le_of_lt (Finset.card_union_le _ _)
      apply lt_of_le_of_lt (Nat.add_le_add (reach_card hd S 3) (reach_card hd P 4))
      rw [hp]
      have : 0 < (d+1)^4 := by positivity
      omega
    obtain ⟨x,hx,hno⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_union,not_or] at hno
    have hn (y) (hy : y ∈ P) : x ∉ reach H {y} 4 :=
      fun h => hno.2 (reach_concat (H := H) (r := 0) (S := P) hy h)
    have hnx : x ∉ P := fun h => hno.2 (reach_mono (H := H) (S := P) (Nat.zero_le 4) h)
    refine ⟨insert x P,by rw [Finset.card_insert_of_notMem hnx,hp],
      Finset.insert_subset hx hP.flex,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hno.1
      exact hP.away y hy
    intro y hy' z hz' hh
    rcases Finset.mem_insert.mp hy' with rfl|hy <;> rcases Finset.mem_insert.mp hz' with rfl|hz
    · rfl
    · exact (hn _ hz (reach_reverse hh)).elim
    · exact (hn _ hy hh).elim
    exact hP.apart _ hy _ hz hh

theorem Scattered.unique (s : Scattered H S P d) (hx : x ∈ P) (hz : z ∈ P)
    (hy : y ∈ reach H {x} 2) (hy' : y ∈ reach H {z} 2) : z = x :=
  s.apart _ hx _ hz (reach_concat hy (reach_reverse hy'))

theorem one_link (e : H.Adj x y) : y ∈ reach H {x} 1 :=
  reach_adj (r := 0) (Finset.mem_singleton_self _) e

theorem pair_link (e : H.Adj x y) (e' : H.Adj y z) : z ∈ reach H {x} 2 :=
  reach_adj (one_link e) e'

theorem center_pair (hd : H.maxDegree ≤ d) (hx : x ∈ flex d H) :
    ∃ U : Finset V, U.card ≤ 2 ∧ (∀ y ∈ U, H.Adj x y) ∧
      (∀ y ∈ U, ∀ z ∈ U, ¬ H.Adj y z) ∧ (H.degree x < d ∨ 2 ≤ U.card) := by
  rcases flex_pair hd hx with h|⟨y,z,hy,hz,hne,he⟩
  · exact ⟨∅,by simp [h]⟩
  refine ⟨{y,z},by simp [hne],?_,?_,Or.inr (by simp [hne])⟩
  · intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> assumption
  intro u hu v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact fun h => h.ne rfl
  · exact he
  · exact fun h => he h.symm
  · exact fun h => h.ne rfl

end Papers.Paper01.KimLiu
