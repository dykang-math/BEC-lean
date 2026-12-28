module

public import Papers.Shared.Combinatorics.Scarf
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace Papers.Shared.Balance

open scoped Classical

open Scarf Scarf.IndexedLOrder

variable {I X : Type*} [Fintype I] [Fintype X] {K M n k g : ℕ}

/- Finite colors can rank the objects by arbitrary integer scores. -/
omit [Fintype I] in
theorem ranked_order (w : X → ℕ) :
    ∃ o : LinearOrder X, ∀ x y, o.le x y → w x ≤ w y := by
  let N := Fintype.card X
  let key x := w x * N + (Fintype.equivFin X x).val
  have mono (x y) (h : key x ≤ key y) : w x ≤ w y := by
    by_contra! hn
    have h₁ := Nat.mul_le_mul_right N hn
    rw [Nat.succ_mul] at h₁
    have h₂ : (Fintype.equivFin X y).val < N := (Fintype.equivFin X y).isLt
    unfold key at h
    omega
  have hi : Function.Injective key := by
    intro x y h
    have ht := le_antisymm (mono x y h.le) (mono y x h.ge)
    unfold key at h
    rw [ht] at h
    exact (Fintype.equivFin X).injective (Fin.ext (Nat.add_left_cancel h))
  exact ⟨LinearOrder.lift' key hi,mono⟩

theorem dominant_scores [Nonempty I] [Nonempty X] (w : X → I → ℕ) (c : X → I) :
    ∃ A : Finset X, A.Nonempty ∧
      ∀ y, ∃ i ∈ A.image c, ∀ x ∈ A, w y i ≤ w x i := by
  let _ : Inhabited I := Classical.inhabited_of_nonempty inferInstance
  let _ : Inhabited X := Classical.inhabited_of_nonempty inferInstance
  choose o ho using fun i => ranked_order (fun x => w x i)
  let _ : IndexedLOrder I X := ⟨o⟩
  obtain ⟨⟨A,B⟩,h⟩ := colorful_room c
  obtain ⟨hdom,he⟩ : isColorful c A B := (Finset.mem_filter.mp h).2
  have hn : B.Nonempty := Nonempty_of_Dominant hdom
  rw [← he] at hn
  refine ⟨A,Finset.image_nonempty.mp hn,fun y => ?_⟩
  obtain ⟨i,hi,hx⟩ := hdom y
  exact ⟨i,he.symm ▸ hi,fun x ha => ho i _ _ (hx _ ha)⟩

abbrev Grid (I : Type*) [Fintype I] (M : ℕ) :=
  {w : I → Fin (M+1) // ∑ i, (w i : ℕ) ≤ M}

def coord (x : Grid I M) (i : I) := (x.val i).val

theorem grid_point {w : I → ℕ} (hw : ∑ i, w i ≤ M) :
    ∃ x : Grid I M, coord x = w := by
  let x (i) : Fin (M+1) := ⟨w i,Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hw)⟩
  exact ⟨⟨x,hw⟩,rfl⟩

/-- The coordinate minima on a dominant cell almost exhaust the budget.
    Every positive coordinate labels some nearby grid point. -/
theorem grid_cover [Nonempty I] (M : ℕ) (c : (I → ℕ) → I) :
    ∃ b : I → ℕ, M < (∑ i, b i) + Fintype.card I ∧
      ∀ i, 0 < b i → ∃ w, c w = i ∧ ∀ j, b j ≤ w j ∧ w j ≤ b j + Fintype.card I := by
  obtain ⟨x₀,_⟩ := grid_point (M := M) (w := fun _ : I => 0) (by simp)
  have : Nonempty (Grid I M) := ⟨x₀⟩
  obtain ⟨A,ha,hd⟩ := dominant_scores (coord (I := I) (M := M)) (fun x => c (coord x))
  choose f hf hmin using fun i => A.exists_min_image (fun x => coord x i) ha
  let C := A.image fun x => c (coord x)
  let b (i) := if i ∈ C then coord (f i) i else 0
  have hb (x) (hx : x ∈ A) (i) : b i ≤ coord x i := by
    unfold b
    split
    · exact hmin i x hx
    exact Nat.zero_le _
  have hl : M < (∑ i, b i) + Fintype.card I := by
    by_contra! h
    obtain ⟨y,hy⟩ := grid_point (M := M) (w := fun i => b i + 1)
      (by simpa [Finset.sum_add_distrib] using h)
    obtain ⟨i,hi,hi'⟩ := hd y
    have hg := hi' _ (hf i)
    change i ∈ C at hi
    rw [hy] at hg
    simp [b,hi] at hg
  refine ⟨b,hl,fun i hi => ?_⟩
  have hmem : i ∈ C := by by_contra h; simp [b,h] at hi
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hmem
  refine ⟨coord x,rfl,fun j => ⟨hb x hx j,?_⟩⟩
  have he : (∑ i, (coord x i - b i)) + (∑ i, b i) = ∑ i, coord x i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hb x hx i)
  have hj := Finset.single_le_sum (f := fun i => coord x i - b i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hh : ∑ i, coord x i ≤ M := x.property
  omega

end Papers.Shared.Balance
