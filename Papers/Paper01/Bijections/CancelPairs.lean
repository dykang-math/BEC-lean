module

public import Papers.Paper01.Bijections.TableSides

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype I] [Fintype J]
variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

omit [Fintype I] [Fintype J] in
theorem Divided.overlap (h : Divided A) (i) (j) : (A.part i ∩ A.batch j).card =
    if A.occupied i j then 2 else 0 := by
  by_cases hi : A.occupied i j
  · rw [ite_eq_left hi,h.twins i j hi]
  rw [ite_eq_right hi,Finset.not_nonempty_iff_eq_empty.mp hi,Finset.card_empty]

omit [Fintype I] in
theorem Divided.remaining (h : Divided A) (i) :
    (A.values i).card + 2*(A.sent i).card = (A.part i).card := by
  have hx := Finset.card_sdiff_add_card_inter (A.part i) (Finset.univ.biUnion A.batch)
  rw [Finset.inter_biUnion,Finset.card_biUnion] at hx
  · rw [Side.sent,line,Finset.card_filter,Finset.mul_sum]
    simp only [h.overlap,mul_ite,mul_one,mul_zero] at hx ⊢
    exact hx
  intro j _ l _ hj
  exact Finset.disjoint_left.mpr (fun _ hu hv =>
    hj (h.unique (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2))

omit [Fintype J] in
theorem Divided.batch_left (h : Divided A) (O : I → J → Prop) (j) :
    ((A.trim O).batch j).card +
      (∑ i, if A.occupied i j ∧ ¬O i j then 2 else 0) = (A.batch j).card := by
  let D := fun i => if O i j then ∅ else A.part i ∩ A.batch j
  have hd : ∀ i, (D i).card = if A.occupied i j ∧ ¬O i j then 2 else 0 := by
    intro i
    by_cases ho : O i j <;> simp [D,ho,h.overlap]
  have he : A.batch j \ (A.trim O).batch j = Finset.univ.biUnion D := by
    ext x
    simp only [Finset.mem_sdiff,Side.trim,Finset.mem_filter,Finset.mem_biUnion,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hx,hn⟩
      have ha : ¬∀ i, x ∈ A.part i → O i j := fun hu => hn ⟨hx,hu⟩
      push Not at ha
      obtain ⟨i,hi,ho⟩ := ha
      exact ⟨i,by simpa [D,ho] using And.intro hi hx⟩
    rintro ⟨i,hi⟩
    by_cases ho : O i j
    · simp [D,ho] at hi
    simp [D,ho] at hi
    exact ⟨hi.2,fun hh => ho (hh.2 i hi.1)⟩
  have hv (i) : D i ⊆ A.part i := by
    dsimp [D]
    split
    · exact Finset.empty_subset _
    exact Finset.inter_subset_left
  have hf := Finset.card_sdiff_add_card_eq_card (A.trim_sub O j)
  rw [he,Finset.card_biUnion (fun i _ k _ hi => Finset.disjoint_left.mpr
    (fun _ hx hy => hi (h.distinct (hv i hx) (hv k hy)))),add_comm] at hf
  simpa only [hd] using hf

theorem Exclusive.balance (hex : Exclusive A B) (h : Divided A) (O : I → J → Prop) (i) :
    (line (cells A B O) i).card + 2*((A.trim O).sent i).card + (B.received i).card =
    (line O i).card + (A.sent i).card +
      ∑ j, if B.occupied j i ∧ ¬O i j then 2 else 0 := by
  simp only [Side.sent,Side.received,line,Finset.card_filter,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : A.occupied i j
  · have hb := hex i j ha
    by_cases ho : O i j <;> simp [cells,h.trim_occupied,Function.swap,ha,hb,ho]
  by_cases hb : B.occupied j i <;> by_cases ho : O i j <;>
    simp [cells,h.trim_occupied,Function.swap,ha,hb,ho]

theorem Accounts.prepare (hc : Accounts A B O) (h : Divided A) (h' : Divided B)
    (hex : Exclusive A B) :
    Prepared (A.trim O) (B.trim (Function.swap O)) (cells A B O) := by
  refine ⟨h.trim O,?_,?_⟩
  · intro i j hij ht
    obtain ⟨hu,hv⟩ := h.trim_occupied.mp ht
    exact hij.elim (fun hh => hh.2.1 hu) (fun hh => hh.1 hv)
  intro i
  have hu := (h.trim O).remaining i
  have hv := h'.batch_left (Function.swap O) i
  have hh := hex.balance h O i
  have hf := hc i
  change _ = (A.part i).card at hu
  rw [Slots,Finset.card_disjSum]
  simp only [Function.swap] at hv ⊢
  omega

omit [Fintype I] [Fintype J] in
theorem Exclusive.swap (h : Exclusive A B) : Exclusive B A :=
  fun i j hi hj => h j i hj hi

theorem Accounts.prepare_swap (hc : Accounts B A (Function.swap O)) (h : Divided A)
    (h' : Divided B) (hex : Exclusive A B) :
    Prepared (B.trim (Function.swap O)) (A.trim O) (Function.swap (cells A B O)) := by
  rw [← cells_swap]
  exact hc.prepare h' h hex.swap

end Papers.Paper01.Table
