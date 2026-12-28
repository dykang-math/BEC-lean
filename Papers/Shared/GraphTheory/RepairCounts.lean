module

public import Papers.Shared.GraphTheory.LocalRepair
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Relabel

open scoped Classical

variable {I J : Type*} [Fintype I] {B : I → I → Prop} {D A : SimpleGraph I}
  {F : Finset I} {n : I → ℕ} {e : Equiv.Perm I} {i j : I}

omit [Fintype I] in
/-- Cover a set by uniformly bounded fibers. -/
theorem cover_size {S : Finset I} {T : Finset J} {l : ℝ} (f : J → Finset I)
    (hs : ∀ x ∈ S, ∃ z ∈ T, x ∈ f z)
    (hc : ∀ z ∈ T, ((f z).card:ℝ) ≤ l) :
    (S.card:ℝ) ≤ T.card*l := by
  have h : S ⊆ T.biUnion f := fun x hx => Finset.mem_biUnion.mpr (hs x hx)
  have hh := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card h).trans Finset.card_biUnion_le)
  rw [Nat.cast_sum] at hh
  exact hh.trans ((Finset.sum_le_sum hc).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]))

variable {c d g : ℝ}

structure Costs (B : I → I → Prop) (D A : SimpleGraph I) (c d g : ℝ) : Prop where
  fromLeft : ∀ i, ((row B i).card:ℝ) ≤ c
  fromRight : ∀ i, ((col B i).card:ℝ) ≤ c
  domain : ∀ i, ((row D.Adj i).card:ℝ) ≤ d
  target : ∀ i, ((row A.Adj i).card:ℝ) ≤ g

omit [Fintype I] in
theorem union_size {S T : Finset I} {a b : ℝ} (hs : (S.card:ℝ) ≤ a) (ht : (T.card:ℝ) ≤ b) :
    ((S ∪ T).card:ℝ) ≤ a+b :=
  ((Nat.cast_le (α := ℝ)).mpr (Finset.card_union_le S T)).trans
    ((Nat.cast_add ..).trans_le (add_le_add hs ht))

omit [Fintype I] in
theorem image_size {X : Type*} {S : Finset X} {a : ℝ} (f : X → I) (hs : (S.card:ℝ) ≤ a) :
    ((S.image f).card:ℝ) ≤ a := ((Nat.cast_le (α := ℝ)).mpr Finset.card_image_le).trans hs

/-- Objects in the movable part with the same label type. -/
def peers (F : Finset I) (n : I → ℕ) (i : I) := F.filter fun j => n j = n i

theorem Costs.exists_repair (h : Costs B D A c d g) (e : Equiv.Perm I) (i : I)
    (hb : 2*c+d+2*d*g < ((peers F n i).card:ℝ)) :
    ∃ j ∈ F, n j = n i ∧ Repairs B D A e i j := by
  let U := (row D.Adj i).biUnion (fun x => (row A.Adj (e x)).image e.symm)
  let V := (row A.Adj (e i)).biUnion (fun x => row D.Adj (e.symm x))
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans (h.domain i)
  have hg : 0 ≤ g := (Nat.cast_nonneg _).trans (h.target i)
  have hu : (U.card:ℝ) ≤ d*g := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.domain i) hg)
    exact cover_size (fun x => (row A.Adj (e x)).image e.symm)
      (fun _ hx => Finset.mem_biUnion.mp hx) (fun x _ => image_size _ (h.target _))
  have hv : (V.card:ℝ) ≤ g*d := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.target (e i)) hd)
    exact cover_size (fun x => row D.Adj (e.symm x))
      (fun _ hx => Finset.mem_biUnion.mp hx) (fun _ _ => h.domain _)
  have ht := union_size (union_size (h.domain i)
    (union_size (image_size e.symm (h.fromLeft i)) (h.fromRight (e i)))) (union_size hu hv)
  obtain ⟨j,hj,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Nat.cast_lt (α := ℝ)).mp (ht.trans_lt (by linarith only [hb] :
      d+(c+c)+(d*g+g*d) < ((peers F n i).card:ℝ))))
  simp only [Finset.mem_union,mem_row,mem_col,not_or] at hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
  refine ⟨j,h₁,h₂,hn.1.1,fun h' => hn.1.2.1 (Finset.mem_image.mpr
    ⟨e j,mem_row.mpr h',e.symm_apply_apply j⟩),hn.1.2.2,?_,?_⟩
  · intro x hx ha
    exact hn.2.1 (Finset.mem_biUnion.mpr ⟨x,mem_row.mpr hx, Finset.mem_image.mpr
      ⟨e j,mem_row.mpr ha.symm,e.symm_apply_apply j⟩⟩)
  intro x hx ha
  exact hn.2.2 (Finset.mem_biUnion.mpr ⟨e x,mem_row.mpr ha,mem_row.mpr
    (by rw [e.symm_apply_apply]; exact hx.symm)⟩)

end Papers.Shared.Relabel
