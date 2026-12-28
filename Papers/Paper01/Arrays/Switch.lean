module

public import Papers.Paper01.Arrays.SwitchPools
public import Papers.Paper01.Arrays.TestHits

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}


structure Switch (P X : Type*) where
  first : P × X
  mid : P × X
  last : P × X

def removed (u : Switch P X) : Finset (P × X) := {u.first,u.mid,u.last}

def added (e : P × X) (u : Switch P X) : Finset (P × X) :=
  {joinEntry e u.first, joinEntry u.first u.mid,
    joinEntry u.mid u.last, joinEntry u.last e}

def Admissible (A : Problem L) (M : Finset (P × X)) (j : J) (e : P × X)
    (u : Switch P X) : Prop :=
  u.mid ∈ M ∩ square L j ∧ u.first ∈ leftPool A M j e u.mid ∧
    u.last ∈ rightPool A M j e u.mid

def Clash (A : Problem L) (U V : Finset (P × X)) : Prop :=
  ∃ i ∈ U, (A.I i ∩ V).Nonempty

def Sound (A : Problem L) (e : P × X) (u : Switch P X) : Prop :=
  (removed u).card = 3 ∧ ¬ Clash A (added e u) (added e u)

def Conflict (A : Problem L) (e f : P × X) (u v : Switch P X) : Prop :=
  (removed u ∩ removed v).Nonempty ∨ Clash A (added e u) (added f v)

variable {u v : Switch P X}

theorem Clash.symm {U V : Finset (P × X)} (h : Clash A U V) : Clash A V U := by
  obtain ⟨i,hi,y,hy⟩ := h
  obtain ⟨hi',hy'⟩ := Finset.mem_inter.mp hy
  exact ⟨y,hy',i,Finset.mem_inter.mpr ⟨A.symm hi',hi⟩⟩

theorem Conflict.symm (h : Conflict A e f u v) : Conflict A f e v u := by
  rcases h with h|h
  · exact .inl (Finset.inter_comm (removed u) _ ▸ h)
  exact .inr h.symm

theorem Admissible.old (h : Admissible A M j e u) :
    removed u ⊆ M ∩ square L j := by
  intro i hi
  simp only [removed,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact left_sub h.2.1
  · exact h.1
  · exact right_sub h.2.2

theorem Admissible.new (h : Admissible A M j e u) (he : e ∈ square L j) :
    added e u ⊆ A.available M ∩ square L j := by
  obtain ⟨ha,hai⟩ := Finset.mem_filter.mp h.2.1
  obtain ⟨hb,hbi⟩ := Finset.mem_filter.mp h.2.2
  obtain ⟨ha',hao⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb',hbo⟩ := Finset.mem_filter.mp hb
  have hx := (Finset.mem_inter.mp ha').2
  have hy := (Finset.mem_inter.mp hb').2
  have hz := (Finset.mem_inter.mp h.1).2
  intro i hi
  simp only [added,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact Finset.mem_inter.mpr ⟨hao,join_square he hx⟩
  · exact Finset.mem_inter.mpr ⟨hai,join_square hx hz⟩
  · exact Finset.mem_inter.mpr ⟨hbi,join_square hz hy⟩
  · exact Finset.mem_inter.mpr ⟨hbo,join_square hy he⟩

omit [Fintype P] in
theorem added_card (e : P × X) (u : Switch P X) : (added e u).card ≤ 4 := by
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right _ 1
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right _ 1
  apply (Finset.card_insert_le _ _).trans
  simp

omit [Fintype P] in
theorem added_fst (e : P × X) (u : Switch P X) :
    (added e u).image Prod.fst = (insert e (removed u)).image Prod.fst := by
  ext p
  simp only [removed,added,joinEntry,Finset.image_insert,Finset.image_singleton,
    Finset.mem_insert,Finset.mem_singleton]
  tauto

omit [Fintype P] in
theorem added_snd (e : P × X) (u : Switch P X) :
    (added e u).image Prod.snd = (insert e (removed u)).image Prod.snd := by
  simp only [removed,added,joinEntry,Finset.image_insert,Finset.image_singleton]

end Papers.Paper01.Arrays
