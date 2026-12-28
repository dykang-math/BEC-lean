module

public import Papers.Shared.GraphTheory.Neighborhood
public import Mathlib.Data.Fintype.Perm

@[expose] public section

noncomputable section

namespace Papers.Shared.Relabel

open scoped Classical

variable {I J : Type*} [Fintype I] {B : I → I → Prop} {D A : SimpleGraph I}
  {F : Finset I} {n : I → ℕ} {e : Equiv.Perm I} {i j : I}

def row {X Y : Type*} [Fintype Y] (B : X → Y → Prop) (x : X) :=
  Finset.univ.filter fun y => B x y

def col {X Y : Type*} [Fintype X] (B : X → Y → Prop) (y : Y) :=
  Finset.univ.filter fun x => B x y

theorem mem_row {C : J → I → Prop} {x : J} : i ∈ row C x ↔ C x i := by simp [row]

theorem mem_col {C : I → J → Prop} {x : J} : i ∈ col C x ↔ C i x := by simp [col]

/-- F lists the movable objects. Nonmembers must retain their labels. -/
def Moves (F : Finset I) (n : I → ℕ) (e : Equiv.Perm I) :=
  (∀ i ∉ F, e i = i) ∧ ∀ i, n (e i) = n i

def Safe (B : I → I → Prop) (D A : SimpleGraph I) (e : Equiv.Perm I) (i : I) :=
  ¬ B i (e i) ∧ ∀ j, D.Adj i j → ¬ A.Adj (e i) (e j)

def Good (B : I → I → Prop) (D A : SimpleGraph I) (e : Equiv.Perm I) :=
  Finset.univ.filter (Safe B D A e)

theorem mem_good : i ∈ Good B D A e ↔ Safe B D A e i := by simp [Good]

/-- Swap i and j before transporting by e. -/
def flipAt (e : Equiv.Perm I) (i j : I) : Equiv.Perm I := (Equiv.swap i j).trans e

omit [Fintype I] in
theorem flip_left : flipAt e i j i = e j := by simp [flipAt]

omit [Fintype I] in
theorem flip_right : flipAt e i j j = e i := by simp [flipAt]

omit [Fintype I] in
theorem flip_other {x : I} (hi : x ≠ i) (hj : x ≠ j) :
    flipAt e i j x = e x := congrArg e (Equiv.swap_apply_of_ne_of_ne hi hj)

omit [Fintype I] in
theorem Moves.flip (he : Moves F n e) (hi : i ∈ F) (hj : j ∈ F) (hn : n j = n i) :
    Moves F n (flipAt e i j) := by
  constructor
  · intro x hx
    rw [flip_other (x := x) (i := i) (j := j) (fun hh => hx (hh.symm ▸ hi)) (fun hh => hx (hh.symm ▸ hj)),he.1 x hx]
  intro x
  by_cases h : x = i
  · rw [h,flip_left,he.2,hn]
  by_cases h' : x = j
  · rw [h',flip_right,he.2,hn]
  rw [flip_other (x := x) (i := i) (j := j) h h',he.2]

/-- Both new labels fit their destinations relative to all unchanged objects. -/
structure Repairs (B : I → I → Prop) (D A : SimpleGraph I) (e : Equiv.Perm I)
    (i j : I) : Prop where
  apart : ¬ D.Adj i j
  left : ¬ B i (e j)
  right : ¬ B j (e i)
  lfree : ∀ x, D.Adj i x → ¬ A.Adj (e j) (e x)
  rfree : ∀ x, D.Adj j x → ¬ A.Adj (e i) (e x)

omit [Fintype I] in
theorem Repairs.targets (h : Repairs B D A e i j) :
    Safe B D A (flipAt e i j) i ∧ Safe B D A (flipAt e i j) j := by
  simp only [Safe,flip_left,flip_right]
  refine ⟨⟨h.left,fun x hx => ?_⟩, h.right,fun x hx => ?_⟩
  · rw [flip_other (x := x) (i := i) (j := j) hx.ne.symm (fun h' => h.apart (h' ▸ hx))]
    exact h.lfree x hx
  rw [flip_other (x := x) (i := i) (j := j) (fun h' => h.apart (h' ▸ hx.symm)) hx.ne.symm]
  exact h.rfree x hx

theorem Repairs.monotone (h : Repairs B D A e i j) :
    Good B D A e ⊆ Good B D A (flipAt e i j) := by
  intro x hx
  have he := mem_good.mp hx
  apply mem_good.mpr
  by_cases hi : x = i
  · exact hi.symm ▸ h.targets.1
  by_cases hj : x = j
  · exact hj.symm ▸ h.targets.2
  unfold Safe
  rw [flip_other (x := x) (i := i) (j := j) hi hj]
  refine ⟨he.1, fun y hy => ?_⟩
  by_cases h₁ : y = i
  · subst y
    rw [flip_left]
    exact fun ha => h.lfree x hy.symm ha.symm
  by_cases h₂ : y = j
  · subst y
    rw [flip_right]
    exact fun ha => h.rfree x hy.symm ha.symm
  rw [flip_other h₁ h₂]
  exact he.2 y hy

end Papers.Shared.Relabel
