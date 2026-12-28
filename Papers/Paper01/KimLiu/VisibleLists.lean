module

public import Papers.Paper01.KimLiu.ClusterSlack
public import Papers.Paper01.KimLiu.ManyReduction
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

variable {Ω : Type} [Fintype Ω] {p : Law Ω} {L : Ω → Finset I}

/-- A random list loses at most h times the missing degree, with the
    corresponding probability bound for every color individually. -/
structure Visible (p : Law Ω) (L : Ω → Finset I) (m h : ℕ) : Prop where
  prob : ∀ i, 1 - h*(m:ℝ)/Fintype.card I ≤ p.prob (fun ω => i ∈ L ω)
  size : ∀ ω (T : Finset I), T.card ≤ (T ∩ L ω).card + h*m

theorem Visible.full (p : Law Ω) (m : ℕ) :
    Visible p (fun _ => (Finset.univ : Finset I)) m 0 := by
  constructor
  · intro i
    simp [Law.prob,flag,Law.avg_const]
  intro ω T
  simp

theorem common_inter (R : SimpleGraph I) (A T : Finset I) :
    T ∩ commonIn R A Finset.univ = commonIn R A T := by
  ext i
  simp [mem_commonIn]

theorem Visible.color [Nonempty I] (hm : ∀ i T, miss R i T ≤ m) (x : V) :
    Visible (equip (V → I)) (fun σ => commonIn R {σ x} Finset.univ) m 1 := by
  constructor
  · intro i
    simp only [Law.prob,mem_commonIn,Finset.mem_univ,true_and,Finset.mem_singleton,forall_eq,
      Nat.cast_one,one_mul]
    rw [equip_coordinate x (fun j => flag (R.Adj i j)),equip_avg,count_flags]
    have hh : (Fintype.card I:ℝ) ≤ (hitsIn R i Finset.univ:ℝ) + m := by
      exact_mod_cast (show Fintype.card I ≤ hitsIn R i Finset.univ + m from
        (Finset.card_univ.symm.trans (hits_miss R i Finset.univ).symm).le.trans
          (Nat.add_le_add_left (hm i _) _))
    change _ ≤ (hitsIn R i Finset.univ:ℝ)/_
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card I : ℝ)),one_mul]
    exact hh
  intro σ T
  rw [common_inter]
  simpa only [Finset.card_singleton] using common_lower_uniform R
    (U := {σ x}) (S := T) (fun i _ => hm i T)

theorem ClusterRange.visible_share (c : ClusterRange d (Fintype.card I) m δ)
    (ht : T.Nonempty) (ht' : T.card ≤ d*m)
    (hq : 0 < q) (hh : h ≤ 1) (hs : q+h ≤ d+1) (hv : Visible p L m h) :
    let v := p.avg fun ω => rankQuota q m (T ∩ L ω).card
    (T.card:ℝ)/Fintype.card I - δ ≤ v ∧
      (q+h ≤ d → (T.card:ℝ)/Fintype.card I + quotaBonus d ≤ v) :=
  c.share ht' hq hs rfl (quota_alternative hq c.pos ht hh
    (lt_of_le_of_lt (Nat.zero_le _) c.large) hv.prob (fun ω => hv.size ω T))

end Papers.Paper01.KimLiu
