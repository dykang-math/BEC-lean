module

public import Papers.Shared.Probability.EqualMixture
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.Batches

open scoped Classical
variable {X : Type*} {A : Finset X} {d w : X → ℝ} {B : ℕ}
  {T : Finset (Finset X)} {L ν : ℝ}

/-- Consecutive batches in nonincreasing order, specified by the
partition and the truncated sum estimate used by the applications. -/
structure Groups (A : Finset X) (d : X → ℝ) (B : ℕ) (T : Finset (Finset X)) : Prop where
  size : ∀ U ∈ T, U.Nonempty ∧ U.card ≤ B
  inside : ∀ U ∈ T, U ⊆ A
  cover : ∀ x ∈ A, ∃ U ∈ T, x ∈ U
  unique : ∀ ⦃U V x⦄, U ∈ T → V ∈ T → x ∈ U → x ∈ V → U = V
  count : T.card * B ≤ A.card + B
  estimate : ∀ w : X → ℝ, ∀ ν L : ℝ, 0 ≤ ν → 0 ≤ L → (∀ x ∈ A, 0 ≤ w x) →
    (∀ U ∈ T, ∑ x ∈ U, w x ≤ ν) →
    ∑ x ∈ A, w x * min (d x) L ≤ ν * (L + (∑ x ∈ A, d x) / B)

theorem first_sum (hl : 0 ≤ L) (hw : ∀ x ∈ A, 0 ≤ w x) (hb : ∑ x ∈ A, w x ≤ ν) :
    ∑ x ∈ A, w x * min (d x) L ≤ ν*L := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hl)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi)

theorem groups_small (ha : A.card ≤ B) (hd : ∀ x ∈ A, 0 ≤ d x) :
    ∃ T, Groups A d B T := by
  by_cases he : A.Nonempty
  · refine ⟨{A},?_,?_,?_,?_,?_,?_⟩
    · simpa using And.intro he ha
    · simp
    · exact fun x hx => ⟨A,Finset.mem_singleton_self _,hx⟩
    · exact fun _ _ _ hu hv _ _ => (Finset.mem_singleton.mp hu).trans
        (Finset.mem_singleton.mp hv).symm
    · simp
    intro w ν L hn hl hw hb
    apply (first_sum hl hw (hb A (Finset.mem_singleton_self _))).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (div_nonneg (Finset.sum_nonneg hd) (Nat.cast_nonneg _))) hn
  rw [Finset.not_nonempty_iff_eq_empty.mp he]
  refine ⟨∅,by simp,by simp,by simp,by simp,by simp,?_⟩
  intro w ν L hn hl _ _
  simpa using mul_nonneg hn hl

theorem Groups.prepend_estimate {U : Finset X} (g : Groups (A \ U) d B T)
    (hB : 0 < B) (hu : U ⊆ A) (hc : U.card = B)
    (hd : ∀ x ∈ A, 0 ≤ d x)
    (ho : ∀ x ∈ A \ U, ∀ y ∈ U, d x ≤ d y)
    (hn : 0 ≤ ν) (hl : 0 ≤ L) (hw : ∀ x ∈ A, 0 ≤ w x)
    (hb : ∀ S ∈ insert U T, ∑ x ∈ S, w x ≤ ν) :
    ∑ x ∈ A, w x * min (d x) L ≤ ν * (L + (∑ x ∈ A, d x) / B) := by
  let a := (∑ x ∈ U, d x) / (B:ℝ)
  have ha : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun x hx => hd _ (hu hx))
    (Nat.cast_nonneg _)
  have hr := g.estimate w ν (min L a) hn (le_min hl ha)
    (fun x hx => hw _ (Finset.mem_sdiff.mp hx).1) (fun S hs => hb S (Finset.mem_insert_of_mem hs))
  have hx : ∀ x ∈ A \ U, d x ≤ a := by
    intro x h
    apply (le_div_iff₀ (Nat.cast_pos.mpr hB)).mpr
    have hm := Finset.sum_le_sum (s := U) (fun y hy => ho x h y hy)
    rwa [Finset.sum_const,nsmul_eq_mul,hc,mul_comm] at hm
  have he : ∑ x ∈ A \ U, w x * min (d x) L =
      ∑ x ∈ A \ U, w x * min (d x) (min L a) := by
    apply Finset.sum_congr rfl
    intro x h
    rw [← min_assoc,min_eq_left ((min_le_left _ _).trans (hx x h))]
  have hi := first_sum (d := d) hl (fun x hx => hw _ (hu hx)) (hb U (Finset.mem_insert_self _ _))
  rw [← Finset.sum_sdiff hu,← Finset.sum_sdiff hu,he,add_div]
  exact (add_le_add hr hi).trans (by
    have hh := mul_le_mul_of_nonneg_left (min_le_right L a) hn
    unfold a at hh
    linarith only [hh])

theorem Groups.prepend {U : Finset X} (g : Groups (A \ U) d B T)
    (hB : 0 < B) (hu : U ⊆ A) (hc : U.card = B)
    (hd : ∀ x ∈ A, 0 ≤ d x)
    (ho : ∀ x ∈ A \ U, ∀ y ∈ U, d x ≤ d y) :
    Groups A d B (insert U T) := by
  have hnm : ∀ S ∈ T, ∀ x ∈ S, x ∉ U := fun S hs x hx =>
    (Finset.mem_sdiff.mp (g.inside S hs hx)).2
  refine ⟨?_,?_,?_,?_,?_,fun w ν L hn hl hw hb =>
    g.prepend_estimate hB hu hc hd ho hn hl hw hb⟩
  · intro S hs
    rcases Finset.mem_insert.mp hs with rfl|hm
    · exact ⟨Finset.card_pos.mp (hc.symm ▸ hB),hc.le⟩
    exact g.size S hm
  · intro S hs
    rcases Finset.mem_insert.mp hs with rfl|hm
    · exact hu
    exact (g.inside S hm).trans Finset.sdiff_subset
  · intro x hx
    by_cases he : x ∈ U
    · exact ⟨U,Finset.mem_insert_self ..,he⟩
    obtain ⟨S,hs,h⟩ := g.cover x (Finset.mem_sdiff.mpr ⟨hx,he⟩)
    exact ⟨S,Finset.mem_insert_of_mem hs,h⟩
  · intro R S x hr hs hx hy
    rcases Finset.mem_insert.mp hr with hu'|hr'
    · subst R
      rcases Finset.mem_insert.mp hs with hu'|hs'
      · exact hu'.symm
      exact (hnm _ hs' x hy hx).elim
    rcases Finset.mem_insert.mp hs with hu'|hs'
    · subst S
      exact (hnm _ hr' x hx hy).elim
    exact g.unique hr' hs' hx hy
  apply (Nat.mul_le_mul_right B (Finset.card_insert_le ..)).trans
  rw [Nat.add_mul,one_mul]
  have ht := g.count
  have he := Finset.card_sdiff_add_card_eq_card hu
  omega

theorem consecutive (hB : 0 < B) (hd : ∀ x ∈ A, 0 ≤ d x) :
    ∃ T, Groups A d B T := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A.card ≤ B
    · exact groups_small he hd
    obtain ⟨U,hU,a,ha,hb⟩ := Papers.Shared.Draws.top_level hB (le_of_not_ge he) d
    obtain ⟨hu,hc⟩ := Finset.mem_powersetCard.mp hU
    have hs : A \ U ⊂ A := by
      apply (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
      exact ⟨x,hu hx,fun h => (Finset.mem_sdiff.mp h).2 hx⟩
    obtain ⟨T,ht⟩ := ih _ hs (fun x hx => hd x (Finset.mem_sdiff.mp hx).1)
    refine ⟨_,ht.prepend hB hu hc hd ?_⟩
    exact fun x hx y hy => (hb x (Finset.mem_sdiff.mp hx).1
      (Finset.mem_sdiff.mp hx).2).trans (ha y hy)

end Papers.Shared.Batches
