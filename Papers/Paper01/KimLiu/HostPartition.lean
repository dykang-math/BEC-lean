module

public import Papers.Paper01.KimLiu.SparseCores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

def exceptional {W I : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (c : W → Option I) (a : ℕ) :=
  Finset.univ.filter fun x => ∃ i, c x ≠ some i ∧ 2*a < miss G x (cell c (some i))

structure Profile {W I : Type} [Fintype W] [Fintype I]
    (G : SimpleGraph W) [DecidableRel G.Adj] (c : W → Option I)
    (d t m p a h z : ℕ) : Prop where
  scale : Scales d (Fintype.card W) m p a h z
  last : 0 < t
  total : Fintype.card I + t = d+1
  missing : ∀ x U, miss G x U ≤ m
  lower : ∀ i, m ≤ (cell c (some i)).card + a
  upper : ∀ i, (cell c (some i)).card ≤ m+a
  cross : ∀ x i, c x = some i → ∀ U, (∀ y ∈ U, c y ≠ some i) → miss G x U ≤ 5*h
  enter : ∀ x i, c x ≠ some i → 4*h ≤ hitsIn G x (cell c (some i))
  rare : (exceptional G c a).card ≤ a
  strong : 2 ≤ t → Robust G m z (cell c none)

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}

omit [Fintype I] in
theorem mem_exceptional : x ∈ exceptional G c a ↔
    ∃ i, c x ≠ some i ∧ 2*a < miss G x (cell c (some i)) := by simp [exceptional]

theorem zone_disjoint (b : Scales d (Fintype.card W) m p a h z)
    (hd : ∀ x U, miss G x U ≤ m) (hs : Sparse G m p S) (ht : Sparse G m p T)
    (he : Disjoint S T) : Disjoint (zone G h S) (zone G h T) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have := (miss_add G x he).le.trans (hd _ _)
  have := hits_miss G x S
  have := hits_miss G x T
  have := mem_zone.mp hx
  have := mem_zone.mp hy
  have := hs.1
  have := ht.1
  obtain ⟨_,_,_,_,_,_⟩ := b.chain
  omega

omit [Fintype W] [Fintype I] in
theorem make_labels (A : I → Finset W) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    ∃ c : W → Option I, ∀ x i, c x = some i ↔ x ∈ A i := by
  let c (x : W) := if h : ∃ i, x ∈ A i then some h.choose else none
  refine ⟨c,fun x i => ?_⟩
  unfold c
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hx => Classical.byContradiction fun hn =>
      Finset.disjoint_left.mp (hd _ _ hn) h.choose_spec hx⟩
  · rename_i h
    exact iff_of_false (by simp) (fun hi => h ⟨_,hi⟩)

theorem profile_of_cores (b : Scales d (Fintype.card W) m p a h z)
    (ht : 0 < t) (he : Fintype.card I + t = d+1) (hd : ∀ x U, miss G x U ≤ m)
    (L : I → Finset W) (hs : ∀ i, Sparse G m p (L i))
    (hp : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (hr : 2 ≤ t → ∀ U, (∀ i, Disjoint U (L i)) → ¬ Sparse G m z U) :
    ∃ c : W → Option I, Profile G c d t m p a h z := by
  obtain ⟨c,hc⟩ := make_labels (fun i => zone G h (L i))
    (fun i j hij => zone_disjoint b hd (hs i) (hs j) (hp i j hij))
  have cell_eq (i : I) : cell c (some i) = zone G h (L i) := by
    ext x
    exact mem_cell.trans (hc x i)
  have hb i := (hs i).zone_bounds hd b
  have hin (i) : L i ⊆ cell c (some i) := by rw [cell_eq]; exact (hb i).1
  refine ⟨c,b,ht,he,hd,?_,?_,?_,?_,?_,?_⟩
  · intro i; rw [cell_eq]; exact (hb i).2.1
  · intro i; rw [cell_eq]; exact (hb i).2.2.1
  · intro x i hx U hu
    have hu' : Disjoint (L i) U := Finset.disjoint_left.mpr fun y hy he =>
      hu y he (mem_cell.mp (hin i hy))
    have := (miss_add G x hu').le.trans (hd _ _)
    have := mem_zone.mp ((hc x i).mp hx)
    have := (hs i).1
    have := hits_miss G x (L i)
    obtain ⟨_,_,_,_⟩ := b.chain
    omega
  · intro x i hx
    exact (le_of_not_gt fun hl => hx ((hc x i).mpr (mem_zone.mpr hl))).trans
      (hitsIn_mono G x (hin i))
  · have sub : exceptional G c a ⊆ Finset.univ.biUnion (fun i => fringe G a (L i)) := by
      intro x hx
      obtain ⟨i,hi,hm⟩ := mem_exceptional.mp hx
      refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem_fringe.mpr
        ⟨fun hy => hi (mem_cell.mp (hin i hy)),?_⟩⟩
      have := hitsIn_mono G x (hin i)
      have := hits_miss G x (cell c (some i))
      have := hits_miss G x (L i)
      have heq := Finset.card_sdiff_add_card_eq_card (hin i)
      have hval := (hb i).2.2.2
      rw [← cell_eq] at hval
      omega
    have hsum : (d+1) * (∑ i, (fringe G a (L i)).card) ≤ Fintype.card I * a := by
      rw [Finset.mul_sum]
      simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hs i).fringe_bound hd b)
    apply (Finset.card_le_card sub).trans
    apply Finset.card_biUnion_le.trans
    exact le_of_mul_le_mul_left (hsum.trans (Nat.mul_le_mul_right _ (by omega))) (by omega)
  · intro ht' U hu
    apply hr ht' U
    intro i
    exact Finset.disjoint_left.mpr fun y hy hl => by
      have heq := (mem_cell.mp (hu hy)).symm.trans (mem_cell.mp (hin i hl))
      contradiction

end Papers.Paper01.KimLiu
