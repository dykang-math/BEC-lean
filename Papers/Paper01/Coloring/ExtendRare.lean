module

public import Papers.Paper01.Coloring.PartialPalette
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}


theorem Rare.protect (h : Rare s G Γ n T B F C) (i : I) :
    Protected Γ n (marked Γ F C i) := by
  let D := fun j => if j ∈ F then C j else ∅
  refine Or.inr ⟨i,D,fun j => ?_,?_⟩
  · by_cases hj : j ∈ F
    · simp [D,hj,h.card j hj]
    simp [D,hj]
  intro x hx
  obtain ⟨j,hj,hy⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨ha,hf⟩ := Finset.mem_inter.mp hj
  exact Finset.mem_biUnion.mpr ⟨j,ha,by simpa [D,hf]⟩

theorem Rare.extend (h : Rare s G Γ n T B F C) (hi : i ∉ F)
    (hx : X.card = n i) (hg : GoodClass s (Fintype.card I) G T X)
    (hw : X ⊆ candidates s G Γ B F C i)
    (ha : Fits s G X (marked Γ F C i)) :
    Rare s G Γ n T B (insert i F) (Function.update C i X) := by
  have he (j) (hj : j ∈ F) : (Function.update C i X) j = C j :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have hv {x} (hx : x ∈ X) := Finset.mem_compl.mp (hw hx)
  refine ⟨h.toBatch.append hi hx hg (fun _ hx => Finset.mem_compl.mpr
    (fun ht => hv hx (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))),?_,?_⟩
  · intro j hj
    unfold Permitted
    rcases Finset.mem_insert.mp hj with rfl|hm
    · rw [Function.update_self]
      exact fun x ha hb => hv ha (Finset.mem_union_left _
        (Finset.mem_union_right _ (mem_col.mpr hb)))
    rw [he _ hm]
    exact h.allowed _ hm
  intro j hj k hk hjk
  rcases Finset.mem_insert.mp hj with hji|hj'
  · subst j
    have hk' := (Finset.mem_insert.mp hk).resolve_left hjk.ne.symm
    rw [Function.update_self,he _ hk']
    exact fun x hx => ha x (Finset.mem_biUnion.mpr ⟨k,Finset.mem_inter.mpr
      ⟨(Γ.mem_neighborFinset ..).mpr hjk,hk'⟩,hx⟩)
  rw [he _ hj']
  rcases Finset.mem_insert.mp hk with hki|hk'
  · subst k
    rw [Function.update_self]
    exact fun x hx => le_of_not_gt (fun ht => hv hx (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_inter.mpr
        ⟨(Γ.mem_neighborFinset ..).mpr hjk.symm,hj'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩)))
  rw [he _ hk']
  exact h.neighbors j hj' k hk' hjk

omit [Fintype I] in
theorem class_of_draw {W A : Finset V} {y : Fin m → V} (hc : Clean G W y)
    (hp : (watch G (Function.Embedding.refl V) T A).passes s K y) :
    (Finset.univ.image y).card = m ∧ Finset.univ.image y ⊆ W ∧
    GoodClass s K G T (Finset.univ.image y) ∧ Fits s G (Finset.univ.image y) A ∧
    overfull s G (Finset.univ.image y) ⊆ (watch G (Function.Embedding.refl V) T A).failures s y := by
  have hh : level s/2 ≤ level s := by unfold level; linarith only [sq_nonneg (Real.log s)]
  have he (x) : (watch G (Function.Embedding.refl V) T A).nbr x = G.neighborFinset x := by
    simp [watch]
  have hs : overfull s G (Finset.univ.image y) ⊆
      (watch G (Function.Embedding.refl V) T A).failures s y := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [he]
    exact hh.trans_lt (Finset.mem_filter.mp hx).2
  refine ⟨by rw [Finset.card_image_of_injective _ hc.inj,Finset.card_univ,Fintype.card_fin],
    ?_,⟨?_,?_,(Nat.cast_le.mpr (Finset.card_le_card hs)).trans hp.2.1⟩,?_,hs⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact hc.mem j
  · intro x hx z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
    exact hc.free j k
  · intro Z hz
    exact (le_of_not_gt (show ¬ ((Real.log s)^2/2 < ((Finset.univ.image y ∩ Z).card:ℝ))
      from hp.1 Z (Finset.mem_image.mpr ⟨Z,hz,by simp⟩))).trans hh
  intro x hx
  have ht := hp.2.2 x hx
  rw [he] at ht
  exact (le_of_not_gt ht).trans hh

end Papers.Paper01.Coloring
