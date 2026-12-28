module

public import Papers.Paper01.KimLiu.FewReduction
public import Papers.Shared.GraphTheory.Nonneighbors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

def Sparse {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj] (m p : ℕ) (S : Finset W) :=
  m ≤ S.card + p ∧ ∀ x ∈ S, hitsIn G x S ≤ p

def Robust {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj] (m z : ℕ) (B : Finset W) :=
  ∀ S ⊆ B, ¬ Sparse G m z S

def zone {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (h : ℕ) (S : Finset W) := Finset.univ.filter (fun x => hitsIn G x S < 4*h)

/-- An exceptional outside vertex spends more than a of its missing neighbors on S. -/
def fringe {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (a : ℕ) (S : Finset W) := Finset.univ.filter (fun x => x ∉ S ∧ a < miss G x S)

/-- Integer scales. z is needed for the residual factor only. -/
structure Scales (d n m p a h z : ℕ) : Prop where
  degree : 2 ≤ d
  div : m = (n+1)/(d+1)
  tiny : 1 ≤ p
  step : p ≤ a
  dim : d+1 ≤ a
  cost : (d+1) * (n * (2*p)) ≤ a*a
  space : 100 * (d+1) * ((d+1) * a) ≤ h
  below : 100 * (d+1)*h ≤ m
  gap : 100 * (d+1)*h ≤ z

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}

theorem Dense.missing (hd : Dense d (Fintype.card W) G)
    (hm : m = (Fintype.card W+1)/(d+1)) (x : W) (S : Finset W) : miss G x S ≤ m := by
  apply (miss_mono G x (Finset.subset_univ S)).trans
  have := hd x
  have := miss_univ G x
  omega

omit [Fintype W] in
theorem Sparse.mono (hs : Sparse G m p S) (hle : p ≤ a) : Sparse G m a S :=
  ⟨hs.1.trans (Nat.add_le_add_left hle _),fun x hx => (hs.2 x hx).trans hle⟩

theorem Scales.chain (b : Scales d n m p a h z) :
    0 < a ∧ p ≤ a ∧ a ≤ h ∧ 100 * (d+1)*a ≤ h ∧
    100*h ≤ m ∧ 100*h ≤ z := by
  have hp : 1 ≤ d+1 := by omega
  have hs := b.space
  have hc := (Nat.mul_le_mul_left (100*(d+1)) (Nat.le_mul_of_pos_left a hp)).trans hs
  have he : 100*h ≤ 100*(d+1)*h := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hp)
  exact ⟨lt_of_lt_of_le (by decide : 0 < 1) (b.tiny.trans b.step),b.step,
    (Nat.le_mul_of_pos_left _ (by omega)).trans hc,hc,he.trans b.below,he.trans b.gap⟩

theorem mem_zone : x ∈ zone G h S ↔ hitsIn G x S < 4*h := by simp [zone]

theorem mem_fringe : x ∈ fringe G a S ↔ x ∉ S ∧ a < miss G x S := by simp [fringe]

omit [Fintype W] in
theorem Sparse.outside (hs : Sparse G m p S) (hd : ∀ x U, miss G x U ≤ m)
    (hx : x ∈ S) (ht : Disjoint S T) : miss G x T ≤ 2*p := by
  have := (miss_add G x ht).le.trans (hd _ _)
  have := hs.2 x hx
  have := hits_miss G x S
  have := hs.1
  omega

theorem Sparse.fringe_bound (hs : Sparse G m p S) (hd : ∀ x U, miss G x U ≤ m)
    (b : Scales d (Fintype.card W) m p a h z) : (d+1)*(fringe G a S).card ≤ a := by
  have hdis : Disjoint S (fringe G a S) :=
    Finset.disjoint_left.mpr fun _ hx hu => (mem_fringe.mp hu).1 hx
  have hb := miss_compare G (fun x hx => (mem_fringe.mp hx).2.le)
    (fun y hy => hs.outside hd hy hdis)
  apply le_of_mul_le_mul_right _ b.chain.1
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (hb.trans
    (Nat.mul_le_mul_right _ (Finset.card_le_univ S)))).trans b.cost

theorem Sparse.zone_bounds (hs : Sparse G m p S) (hd : ∀ x U, miss G x U ≤ m)
    (b : Scales d (Fintype.card W) m p a h z) :
    S ⊆ zone G h S ∧ m ≤ (zone G h S).card + a ∧ (zone G h S).card ≤ m+a ∧
      (zone G h S \ S).card ≤ a := by
  obtain ⟨ha,hs₁,hs₂,_,hm,_⟩ := b.chain
  have hin : S ⊆ zone G h S := fun x hx =>
    mem_zone.mpr (lt_of_le_of_lt (hs.2 _ hx) (by omega))
  have hdif : (zone G h S \ S) ⊆ fringe G a S := by
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_sdiff.mp hx
    exact mem_fringe.mpr ⟨he,by have := mem_zone.mp hx; have := hits_miss G x S; have := hs.1; omega⟩
  have hex := (Finset.card_le_card hdif).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (hs.fringe_bound hd b))
  have hs' : S.card ≤ m+p := by
    have hn := hs.1
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have := hits_miss G x S
    have := hs.2 x hx
    have := hd x S
    omega
  have := Finset.card_sdiff_add_card_eq_card hin
  have := hs.1
  refine ⟨hin, by omega, ?_, hex⟩
  have he : S.card + (zone G h S \ S).card ≤ m+a := by
    have hb := hs.fringe_bound hd b
    have := b.degree
    have hle := Nat.mul_le_mul (show 2 ≤ d+1 by omega) (Finset.card_le_card hdif)
    have hx : 2*p ≤ a := by
      have hn : a ≤ Fintype.card W := le_trans (by omega : a ≤ S.card) (Finset.card_le_univ _)
      apply le_of_mul_le_mul_left _ ha
      exact (Nat.mul_le_mul_right _ hn).trans
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans b.cost)
    omega
  omega

end Papers.Paper01.KimLiu
