module

public import Papers.Paper01.Bijections.CancelPairs

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype I] [Fintype J]
variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

variable {u v : W} {z : J ⊕ W} {z' : I ⊕ V}

abbrev Fill (A : Side V I J) (B : Side W J I) (C : I → J → Prop) :=
  ∀ i, ↥(Slots B C i) ≃ ↥(A.values i)

def Placed (r : Fill A B C) (i : I) (p : J ⊕ W) (x : V) :=
  ∃ hp : p ∈ Slots B C i, (r i ⟨p,hp⟩).val = x

variable {r : Fill A B C} {c : Fill B A (Function.swap C)}

omit [Fintype I] in
theorem Placed.inValue (h : Placed r i z x) : x ∈ A.values i := by
  obtain ⟨hz,rfl⟩ := h
  exact (r i ⟨z,hz⟩).property

omit [Fintype I] in
theorem Placed.part (h : Placed r i z x) : x ∈ A.part i := (mem_values.mp h.inValue).1

omit [Fintype I] in
theorem Placed.not_batch (h : Placed r i z x) (j) : x ∉ A.batch j :=
  (mem_values.mp h.inValue).2 j

omit [Fintype I] in
theorem Placed.cell (h : Placed r i (.inl j) x) : C i j :=
  mem_line.mp (Finset.inl_mem_disjSum.mp h.choose)

omit [Fintype I] in
theorem Placed.batch (h : Placed r i (.inr u) x) : u ∈ B.batch i :=
  Finset.inr_mem_disjSum.mp h.choose

omit [Fintype I] in
theorem Placed.same (h : Placed r i z x) (h' : Placed r i z y) : x = y :=
  h.choose_spec.symm.trans h'.choose_spec

omit [Fintype I] in
theorem Placed.source {t : J ⊕ W} (h : Placed r i z x) (h' : Placed r i t x) : z = t :=
  congrArg Subtype.val ((r i).injective (Subtype.ext (h.choose_spec.trans h'.choose_spec.symm)))

omit [Fintype I] in
theorem Placed.origin {t : J ⊕ W} (hd : Divided A) (h : Placed r i z x)
    (h' : Placed r i' t x) : i = i' ∧ z = t := by
  have hi := hd.distinct h.part h'.part
  subst i'
  exact ⟨rfl,h.source h'⟩

/-- Assignments not already in the partial packing. -/
def New (r : Fill A B C) (c : Fill B A (Function.swap C)) (x : V) (y : W) :=
  (∃ i j, Placed r i (.inl j) x ∧ Placed c j (.inl i) y) ∨
  (∃ i, Placed r i (.inr y) x) ∨ (∃ j, Placed c j (.inr x) y)

theorem New.swap (h : New r c x u) : New c r u x := by
  rcases h with ⟨i,j,hi,hj⟩|hi|hj
  · exact .inl ⟨j,i,hj,hi⟩
  · exact .inr (.inr hi)
  exact .inr (.inl hj)

theorem New.out (h : New r c x u) (hA : Divided A) : x ∉ A.fixed := by
  rcases h with ⟨i,j,hi,_⟩|⟨i,hi⟩|⟨j,hj⟩
  · exact fun hx => Finset.disjoint_left.mp (hA.fixed_part i) hx hi.part
  · exact fun hx => Finset.disjoint_left.mp (hA.fixed_part i) hx hi.part
  exact fun hx => Finset.disjoint_left.mp (hA.fixed_batch j) hx hj.batch

theorem New.unique (hA : Divided A) (h : New r c x u) (h' : New r c x v) : u = v := by
  rcases h with ⟨i,j,hi,hj⟩|⟨i,hi⟩|⟨j,hj⟩ <;>
    rcases h' with ⟨k,l,hk,hl⟩|⟨k,hk⟩|⟨l,hl⟩
  · obtain ⟨rfl,he⟩ := hi.origin hA hk
    obtain rfl := Sum.inl.inj he
    exact hj.same hl
  · cases (hi.origin hA hk).2
  · exact (hi.not_batch l hl.batch).elim
  · cases (hi.origin hA hk).2
  · exact Sum.inr.inj (hi.origin hA hk).2
  · exact (hi.not_batch l hl.batch).elim
  · exact (hk.not_batch j hj.batch).elim
  · exact (hk.not_batch j hj.batch).elim
  obtain rfl := hA.unique hj.batch hl.batch
  exact hj.same hl

theorem Divided.total (hA : Divided A) (r : Fill A B C) (c : Fill B A (Function.swap C))
    (hx : x ∉ A.fixed) : ∃ y, New r c x y := by
  by_cases ht : ∃ j, x ∈ A.batch j
  · obtain ⟨j,hj⟩ := ht
    have hp : Sum.inr x ∈ Slots A (Function.swap C) j := Finset.inr_mem_disjSum.mpr hj
    exact ⟨_,.inr (.inr ⟨j,hp,rfl⟩)⟩
  obtain ⟨i,hi⟩ := ((hA.all x).resolve_left hx).resolve_right ht
  have hv : x ∈ A.values i := mem_values.mpr ⟨hi,fun j hj => ht ⟨j,hj⟩⟩
  obtain ⟨⟨j|y,hp⟩,he⟩ := (r i).surjective ⟨x,hv⟩
  · have hj : C i j := mem_line.mp (Finset.inl_mem_disjSum.mp hp)
    have hq : Sum.inl i ∈ Slots A (Function.swap C) j :=
      Finset.inl_mem_disjSum.mpr (mem_line.mpr hj)
    exact ⟨_,.inl ⟨i,j,⟨hp,congrArg Subtype.val he⟩,hq,rfl⟩⟩
  exact ⟨y,.inr (.inl ⟨i,hp,congrArg Subtype.val he⟩)⟩

end Papers.Paper01.Table
