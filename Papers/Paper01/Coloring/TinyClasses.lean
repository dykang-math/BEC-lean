module

public import Papers.Paper01.Coloring.JoinPalette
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


omit [Fintype I] in
theorem no_excess (h : (X.card:ℝ) ≤ level s) (x : V) : ¬ excess s G X x :=
  not_lt_of_ge ((Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans h)

omit [Fintype I] in
theorem short_class (h : (X.card:ℝ) ≤ level s) (hk : 0 ≤ K)
    (hf : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) : GoodClass s K G T X := by
  refine ⟨hf,fun _ _ => (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans h,?_⟩
  have hh : overfull s G X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun x hx => no_excess h x (Finset.mem_filter.mp hx).2)
  rw [hh,Finset.card_empty,Nat.cast_zero]
  exact mul_nonneg (inv_nonneg.mpr (Even.pow_nonneg (by decide) _)) hk

omit [Fintype I] in
theorem short_count (h : Batch s K G n T F C)
    (ht : ∀ i ∈ F, (n i:ℝ) ≤ level s) (x : V) : countAt s G F C x = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hi,hx⟩ := Finset.mem_filter.mp hi
  exact no_excess (by rw [h.card i hi]; exact ht i hi) x hx

theorem SmallClasses.single_peak (hc : SmallClasses s L β Γ n T) 
    (he : peak L n = 1) (hi : i ∈ popular L n) : n i = 1 := by
  have hn := (peak_interval hi).1
  have hl := (mem_popular.mp hi).1
  have ht := hc.two
  omega

theorem Problem.peak_one (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Room s γ L β) (he : peak L n = 1) :
    Solvable s G Γ n T B := by
  obtain ⟨C,hr,hu⟩ := h.rare_colors hc hs
  let F := popular L n
  let Z := vacant Fᶜ C
  have hn : ∀ i ∈ F, n i = 1 := fun i hi => hc.single_peak he hi
  have hv : Fintype.card ↥F = Fintype.card ↥Z := by
    rw [Fintype.card_coe,Fintype.card_coe,show Z.card = ∑ i ∈ F, n i from
      hr.toBatch.vacant_card hc.total,Finset.sum_congr rfl hn,Finset.sum_const,smul_eq_mul,mul_one]
  let e := Fintype.equivOfCardEq hv
  let D := fun i => if hi : i ∈ F then ({(e ⟨i,hi⟩).val} : Finset V) else ∅
  have hd (i) (hi : i ∈ F) : D i = {(e ⟨i,hi⟩).val} := by simp [D,hi]
  have hh : Batch s (Fintype.card I) G n T F D := by
    refine ⟨fun i hi => by rw [hd _ hi,Finset.card_singleton,hn _ hi],?_,?_⟩
    · intro x i j hi hj hx hy
      rw [hd _ hi, Finset.mem_singleton] at hx
      rw [hd _ hj, Finset.mem_singleton] at hy
      exact congrArg Subtype.val (e.injective (Subtype.ext (hx.symm.trans hy)))
    intro i hi
    rw [hd _ hi]
    apply short_class (by rw [Finset.card_singleton,Nat.cast_one]; linarith [hs.level])
      (Nat.cast_nonneg _)
    simp
  apply h.join hc hs.toReady hr hu hh
  · intro i hi
    rw [hd _ hi]
    exact Finset.singleton_subset_iff.mpr (e ⟨i,hi⟩).property
  intro x
  rw [short_count hh (fun i hi => by rw [hn i hi,Nat.cast_one]; linarith [hs.level]),
    Nat.cast_zero]
  have hsp : 0 < s := by linarith [hs.large]
  positivity

end Papers.Paper01.Coloring
