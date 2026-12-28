module

public import Papers.Paper01.KimLiu.AnchorChoices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Regular
variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {R : SimpleGraph I} {U : I → Finset W}
  {X S A D : Finset V} {i : I} {x y z : V}
  {d n m k c a r t M K J Z : ℕ} {δ ε η p e γ : ℝ} {f : V → I}

variable {L : V → Finset W} {B : Finset W} {C : Finset I}

omit [Fintype V] [DecidableRel H.Adj] [Fintype I] in
theorem HomOn.insert (h : HomOn H R X f) (hx : x ∉ X)
    (he : ∀ y ∈ X, H.Adj x y → R.Adj i (f y)) :
    HomOn H R (insert x X) (Function.update f x i) := by
  have hh : HomOn H R {x} (fun _ => i) := by
    intro y hy z hz e
    exact (e.ne ((Finset.mem_singleton.mp hy).trans (Finset.mem_singleton.mp hz).symm)).elim
  rw [← Finset.singleton_union]
  exact hh.glue h (fun y hy => by simp [Finset.mem_singleton.mp hy])
    (fun y hy => Function.update_of_ne (fun h : y = x => hx (h ▸ hy)) _ _)
    (fun y hy => by rw [Finset.mem_singleton.mp hy];exact he)

omit [Fintype V] [Fintype I] in
theorem population_insert (hx : x ∉ X) (f : V → I) (i j : I) :
    (population (insert x X) (Function.update f x i) {j}:ℝ) =
      (if i = j then 1 else 0) + population X f {j} := by
  rw [← Finset.singleton_union,population_glue (f := fun _ => i) (g := f)
    (Finset.disjoint_singleton_left.mpr hx)
    (fun y hy => by simp [Finset.mem_singleton.mp hy])
    (fun y hy => Function.update_of_ne (fun h : y = x => hx (h ▸ hy)) _ _)]
  by_cases h : i = j <;> simp [population,h]

/-- Choose colors for the entire anchor set by induction, maintaining
    the load bound also for the last assigned vertex. -/
theorem light_hom [Nonempty I] (hd : H.maxDegree ≤ d)
    (b : ClusterRange d (Fintype.card I) m δ) (hm : ∀ i T, miss R i T ≤ m)
    (bad : V → Finset I) (hs : Disjoint S X)
    (hb : ∀ x ∈ X, (bad x).card ≤ (H.neighborFinset x ∩ S).card*m)
    (ha : 4*((d:ℝ)+1)*X.card ≤ γ*Fintype.card I*c) (hc : 2 ≤ γ*c) :
    ∃ f, HomOn H R X f ∧ (∀ x ∈ X, f x ∉ bad x) ∧
      ∀ i, (population X f {i}:ℝ) ≤ γ*c := by
  induction X using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Classical.arbitrary I,fun _ h => (Finset.notMem_empty _ h).elim,
      by simp,fun i => ?_⟩
    simp only [population,Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
    linarith only [hc]
  | @insert x X hx ih =>
    have h₁ := hs.mono_right (Finset.subset_insert x X)
    have h₂ := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr
      (Finset.card_le_card (Finset.subset_insert x X)))
      (show 0 ≤ 4*((d:ℝ)+1) by positivity)).trans ha
    obtain ⟨f,hf,hf',hl⟩ := ih h₁ (fun y hy => hb y (Finset.mem_insert_of_mem hy)) h₂
    obtain ⟨i,hi,hi'⟩ := light_choice b (anchor_options hd h₁
      (hb x (Finset.mem_insert_self _ _)) hm f) f h₂ hc
    obtain ⟨hi,hg⟩ := mem_commonIn.mp hi
    refine ⟨_,hf.insert hx (i := i) (fun y hy he => hg _ (Finset.mem_image_of_mem _
      (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr he,hy⟩))),?_,fun j => ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · rw [Function.update_self];exact (Finset.mem_sdiff.mp hi).2
      rw [Function.update_of_ne (show y ≠ x from fun he => hx (he ▸ h))]
      exact hf' y h
    rw [population_insert hx]
    split
    · rename_i he;rw [← he,add_comm]; exact hi'
    rw [zero_add];exact hl j

end Papers.Paper01.KimLiu
