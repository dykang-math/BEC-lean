module

public import Papers.Paper01.Coloring.FrequentColors
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}

theorem size_le_top (n : I → ℕ) (i : I) : n i ≤ topSize n :=
  Finset.le_sup (Finset.mem_univ _)

omit [Fintype I] [DecidableRel G.Adj] [Fintype V] in
theorem Split.tiny (h : Split n C) (hs : ∀ i, (n i:ℝ) ≤ level s)
    (hf : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y) :
    Partition s G n T C := by
  refine ⟨h,hf,fun i _ _ => ?_⟩
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
  rw [h.card]
  exact hs i

omit [Fintype I] in
theorem Split.fits (h : Split n C) (hs : ∀ i, (n i:ℝ) ≤ level s) (i j : I) :
    Fits s G (C i) (C j) := by
  intro x _
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
  rw [h.card]
  exact hs i

theorem Split.no_conflicts (h : Split n C) (hs : ∀ i, (n i:ℝ) ≤ level s) (i : I) :
    row (conflict s G C).Adj i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  exact fun j hj => (mem_row.mp hj).2 ⟨h.fits hs i j,h.fits hs j i⟩

theorem bucket_one (hn : topSize n ≤ 1) : (bucket n 1).card = ∑ i, n i := by
  unfold bucket
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hh := (size_le_top n i).trans hn
  split <;> omega

theorem split_single (hn : topSize n ≤ 1) (he : ∑ i, n i = Fintype.card V) :
    ∃ C : I → Finset V, Split n C := by
  let S := bucket n 1
  let e : ↥S ≃ V := Fintype.equivOfCardEq ((Fintype.card_coe S).trans ((bucket_one hn).trans he))
  let C := fun i => if hi : i ∈ S then ({e ⟨i,hi⟩} : Finset V) else ∅
  have hx {i x} (h : x ∈ C i) : ∃ a : ↥S, a.val = i ∧ x = e a := by
    by_cases hi : i ∈ S
    · exact ⟨⟨i,hi⟩,rfl,by simpa [C,hi] using h⟩
    simp [C,hi] at h
  refine ⟨C, fun i => ?_, fun x => ?_, ?_⟩
  · have ht := (size_le_top n i).trans hn
    by_cases hi : i ∈ S
    · simp [C,hi,mem_bucket.mp hi]
    have hh : n i ≠ 1 := mt mem_bucket.mpr hi
    simp [C,hi,show n i = 0 by omega]
  · obtain ⟨i,rfl⟩ := e.surjective x
    exact ⟨i.val, by simp [C,i.property]⟩
  intro x i j hi hj
  obtain ⟨a,ha,he⟩ := hx hi
  obtain ⟨b,hb,hf⟩ := hx hj
  exact ha.symm.trans ((congrArg Subtype.val (e.injective (he.symm.trans hf))).trans hb)

theorem Problem.single (h : Problem s γ β G Γ n T B) (hn : topSize n ≤ 1)
    (hl : 1 ≤ level s) (hb : 0 ≤ β) (ht : β < 1/2) : Solvable s G Γ n T B := by
  obtain ⟨C,hc⟩ := split_single hn h.total
  have hu (i : I) := (size_le_top n i).trans hn
  have hx (i) : (n i:ℝ) ≤ level s := le_trans (by exact_mod_cast hu i) hl
  have hp : Partition s G n T C := hc.tiny hx (fun i x h₁ y h₂ ha =>
    ha.ne (Finset.card_le_one.mp (by rw [hc.card]; exact hu i) x h₁ y h₂))
  let F := bucket n 1
  have he : F.card = Fintype.card V := (bucket_one hn).trans h.total
  have hq : Costs (disallow B C) (conflict s G C) Γ (β*Fintype.card V) 0 (Fintype.card I) := by
    refine ⟨fun i => ?_,fun i => (h.label_cost hc hb i).2,
      fun i => by simp [hc.no_conflicts hx],fun i => Nat.cast_le.mpr (Finset.card_le_univ _)⟩
    have ht := cover_size (S := row (disallow B C) i) (T := C i) (row B) (l := β*Fintype.card V)
      (by
        intro j hj
        have hh := mem_row.mp hj
        unfold disallow Permitted at hh
        push Not at hh
        obtain ⟨x,hh,hf⟩ := hh
        exact ⟨x,hh,mem_row.mpr hf⟩)
      (fun x _ => (h.atVertex x).trans (mul_le_mul_of_nonneg_left (min_le_right ..) hb))
    rw [hc.card] at ht
    exact ht.trans (mul_le_of_le_one_left (by positivity) (by exact_mod_cast hu i))
  have hm (i) (hi : i ∈ F) :
      2*(β*Fintype.card V)+0+2*0*(Fintype.card I:ℝ) < ((peers F n i).card:ℝ) := by
    have hj : peers F n i = F :=
      Finset.filter_true_of_mem (fun j hj => (mem_bucket.mp hj).trans (mem_bucket.mp hi).symm)
    have hv : (0:ℝ) < Fintype.card V :=
      Nat.cast_pos.mpr (he ▸ Finset.card_pos.mpr ⟨i,hi⟩)
    rw [hj,he]
    linarith only [mul_lt_mul_of_pos_right ht hv]
  have hm' (i) (hi : i ∉ F) : ¬ disallow B C i i := by
    have ht : n i ≠ 1 := mt mem_bucket.mpr hi
    have he : C i = ∅ := Finset.card_eq_zero.mp ((hc.card i).trans
      (by have := hu i; omega))
    simp [disallow,Permitted,he]
  obtain ⟨e,he',hs⟩ := hq.assign hm hm' (fun i _ j _ ha =>
    False.elim (by have := mem_row.mpr ha; rw [hc.no_conflicts hx] at this; simp at this))
  exact hp.transport he' hs

end Papers.Paper01.Coloring
