module

public import Papers.Paper01.Parts.HeavyParts

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype I] [Fintype J]

/-- One orientation of the table. Parts have indices in I. A batch
is sent to a part of the opposite graph, indexed by J. -/
structure Side (V I J : Type*) where
  part : I → Finset V
  batch : J → Finset V
  fixed : Finset V

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

def line (O : I → J → Prop) (i : I) := Finset.univ.filter (O i)

omit [Fintype I] in
theorem mem_line : j ∈ line O i ↔ O i j := by simp [line]

def Side.occupied (A : Side V I J) (i : I) (j : J) :=
  (A.part i ∩ A.batch j).Nonempty

/-- The two different counts of pairs in a line, one per occupied cell. -/
abbrev Side.sent (A : Side V I J) := line A.occupied
abbrev Side.received (A : Side V I J) := line (Function.swap A.occupied)

def Side.values (A : Side V I J) (i : I) :=
  A.part i \ Finset.univ.biUnion A.batch

/-- The sets of vertices in a batch and in a part may overlap.
An overlap consists of both ends of one pair. -/
structure Divided (A : Side V I J) : Prop where
  distinct : ∀ ⦃i i' x⦄, x ∈ A.part i → x ∈ A.part i' → i = i'
  unique : ∀ ⦃j j' x⦄, x ∈ A.batch j → x ∈ A.batch j' → j = j'
  fixed_part : ∀ i, Disjoint A.fixed (A.part i)
  fixed_batch : ∀ j, Disjoint A.fixed (A.batch j)
  all : ∀ x, x ∈ A.fixed ∨ (∃ i, x ∈ A.part i) ∨ ∃ j, x ∈ A.batch j
  twins : ∀ i j, A.occupied i j → (A.part i ∩ A.batch j).card = 2

def Exclusive (A : Side V I J) (B : Side W J I) :=
  ∀ i j, A.occupied i j → ¬ B.occupied j i

/-- F1, with counts of pairs moved to opposite sides of the equality. -/
def Accounts (A : Side V I J) (B : Side W J I) (O : I → J → Prop) :=
  ∀ i, (line O i).card + (B.batch i).card + (A.sent i).card =
    (A.part i).card + (B.received i).card

/-- Cancel every pair in a closed cell. The part itself does not change. -/
def Side.trim (A : Side V I J) (O : I → J → Prop) : Side V I J where
  part := A.part
  batch := fun j => (A.batch j).filter fun x => ∀ i, x ∈ A.part i → O i j
  fixed := A.fixed

/-- The cells requiring two random positions after cancellations. -/
def cells (A : Side V I J) (B : Side W J I) (O : I → J → Prop) (i : I) (j : J) :=
  (O i j ∧ ¬ A.occupied i j ∧ ¬ B.occupied j i) ∨
    (¬ O i j ∧ (A.occupied i j ∨ B.occupied j i))

def Slots (B : Side W J I) (C : I → J → Prop) (i : I) :=
  (line C i).disjSum (B.batch i)

structure Prepared (A : Side V I J) (B : Side W J I) (C : I → J → Prop) : Prop where
  divided : Divided A
  vacant : ∀ i j, C i j → ¬ A.occupied i j
  count : ∀ i, (Slots B C i).card = (A.values i).card

omit [Fintype I] in
theorem mem_values : x ∈ A.values i ↔ x ∈ A.part i ∧ ∀ j, x ∉ A.batch j := by
  simp [Side.values]

omit [Fintype J] in
theorem Side.trim_sub (A : Side V I J) (O : I → J → Prop) (j : J) :
    (A.trim O).batch j ⊆ A.batch j := Finset.filter_subset _ _

omit [Fintype J] in
theorem Divided.trim_inter (h : Divided A) :
    (A.trim O).part i ∩ (A.trim O).batch j =
    if O i j then A.part i ∩ A.batch j else ∅ := by
  ext v
  by_cases he : O i j
  · simp only [he,ite_true,Side.trim,Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨hu,hv⟩ => ⟨hu,hv,fun _ ht => (h.distinct hu ht) ▸ he⟩⟩
  simp only [he,ite_false,Side.trim,Finset.mem_inter,Finset.mem_filter,Finset.notMem_empty,iff_false]
  exact fun ⟨hv,_,ht⟩ => he (ht i hv)

omit [Fintype J] in
theorem Divided.trim_occupied (h : Divided A) :
    (A.trim O).occupied i j ↔ A.occupied i j ∧ O i j := by
  unfold Side.occupied
  rw [h.trim_inter]
  split <;> simp_all only [and_true,and_false,Finset.not_nonempty_empty]

omit [Fintype J] in
theorem Divided.trim (h : Divided A) (O : I → J → Prop) : Divided (A.trim O) := by
  refine ⟨h.distinct,fun _ _ _ hi hj => h.unique (A.trim_sub O _ hi) (A.trim_sub O _ hj),
    h.fixed_part,fun j => (h.fixed_batch j).mono_right (A.trim_sub O j),?_,?_⟩
  · intro x
    rcases h.all x with hx|hx|⟨j,hj⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    by_cases ht : ∃ i, x ∈ A.part i
    · exact .inr (.inl ht)
    exact .inr (.inr ⟨j,Finset.mem_filter.mpr ⟨hj,fun i hi => (ht ⟨i,hi⟩).elim⟩⟩)
  intro i j hc
  obtain ⟨hi,hj⟩ := h.trim_occupied.mp hc
  rw [h.trim_inter,ite_eq_left hj,h.twins i j hi]

omit [Fintype I] [Fintype J] in
theorem cells_swap (A : Side V I J) (B : Side W J I) (O : I → J → Prop) :
    cells B A (Function.swap O) = Function.swap (cells A B O) := by
  funext j i
  simp only [cells,Function.swap,and_comm (a := ¬B.occupied j i),
    or_comm (a := B.occupied j i)]

end Papers.Paper01.Table
