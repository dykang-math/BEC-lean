module

public import Papers.Paper01.KimLiu.VisibleLists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared


open Balance Draws PermutationStats
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V}
  {R : SimpleGraph I} {X S P Y : Finset V} {T B C : Finset I} {i : I}
  {d m k q j t r h : ℕ} {a b ε θ α δ : ℝ}

variable {v z : ℝ}

variable [Nonempty I] [DecidableRel H.Adj] {E : Finset V}
  {L : (V → I) → V → Finset I} {key : V → V} {x y z' : V} {e : ℝ}

/-- Outside E each list is unrestricted or is cut by a single
    uniformly sampled color. The centers P gain one rank. -/
structure TestLists (H : SimpleGraph V) [DecidableRel H.Adj]
    (X P E : Finset V) (L : (V → I) → V → Finset I) (d m : ℕ) : Prop where
  sub : P ⊆ X
  good : Disjoint P E
  loss : ∀ x ∈ X, x ∉ E → ∃ h : ℕ, h ≤ 1 ∧
    (group H X x).card + h ≤ d+1 ∧ (x ∈ P → (group H X x).card + h ≤ d) ∧
      Visible (equip (V → I)) (fun σ => L σ x) m h

def credit (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (L : (V → I) → V → Finset I) (m : ℕ) (T : Finset I) (x : V) (σ : V → I) :=
  rankQuota (group H X x).card m (T ∩ L σ x).card

theorem TestLists.point (c : ClusterRange d (Fintype.card I) m δ)
    (hl : TestLists H X P E L d m) (ht : T.Nonempty) (ht' : T.card ≤ d*m) (hx : x ∈ X) :
    (T.card:ℝ)/Fintype.card I - δ + flag (x ∈ P)*quotaBonus d - flag (x ∈ E)
      ≤ (equip _).avg (credit H X L m T x) := by
  have hg : 0 < (group H X x).card := Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  by_cases he : x ∈ E
  · have hn : x ∉ P := Finset.disjoint_right.mp hl.good he
    apply le_trans _ ((equip _).avg_nonneg fun σ _ =>
      (quota_unit hg c.pos (T ∩ L σ x).card).1)
    have hu := (c.units ht' rfl).2.2.2
    simp only [flag,hn,he,↓reduceIte,zero_mul,add_zero]
    linarith only [hu,c.rate,quotaBonus_pos d]
  obtain ⟨h,hh,hs,hp,hv⟩ := hl.loss x hx he
  obtain ⟨h₁,h₂⟩ := c.visible_share ht ht' hg hh hs hv
  simp only [flag,he,↓reduceIte,sub_zero]
  split
  · rename_i hx'
    rw [one_mul]
    exact (add_le_add_left (sub_le_self _ c.rate.le) _).trans (h₂ (hp hx'))
  rw [zero_mul,add_zero]
  exact h₁

theorem TestLists.total (c : ClusterRange d (Fintype.card I) m δ)
    (hl : TestLists H X P E L d m) (ht : T.Nonempty) (ht' : T.card ≤ d*m) :
    X.card*((T.card:ℝ)/Fintype.card I - δ) + P.card*quotaBonus d - E.card
      ≤ ∑ x ∈ X, (equip _).avg (credit H X L m T x) := by
  have hh := Finset.sum_le_sum (s := X) fun x hx => hl.point c ht ht' hx
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.sum_mul,count_flags,count_flags] at hh
  have he : X.filter (· ∈ P) = P := by
    ext x
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun h => hl.sub h)
  rw [he] at hh
  exact (sub_le_sub_left (Nat.cast_le.mpr (Finset.card_le_card
    (show X.filter (· ∈ E) ⊆ E from fun _ h => (Finset.mem_filter.mp h).2))) _).trans hh

end Papers.Paper01.KimLiu
