module

public import Papers.Paper01.Arrays.SwitchRates
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks Papers.Shared

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}
  {u v : Switch P X} {D : Menu P X}

variable {U : Finset (P × X)}

theorem Built.written (h : Built D A M j e t ζ ζ') (hu : u ∈ D.clean A e) :
    added e u ⊆ square L j :=
  ((h.choices _ (Finset.mem_filter.mp hu).1).new h.anchor).trans Finset.inter_subset_right

theorem Built.outer_row (h : Built D A M j e t ζ ζ') (hs : Stock D A e)
    (hm : matching L M) (hv : M ⊆ entries L) (ht : 0 < t) (hz : 0 < ζ) :
    freq (D.clean A e) (fun u => joinEntry e u.first ∈ U) ≤
      2 / (t * ζ^2) * entryMass L (U ∩ row L e.2) := by
  have ha : row L e.2 ⊆ square L j := by
    have hb := line_square L (.inl e.2)
    change row L e.2 ⊆ square L (rowIndex L e.2) at hb
    rwa [((mem_square L _ _).mp h.anchor).2] at hb
  rw [mass_of_subset L (Finset.inter_subset_right.trans ha)]
  have hp : ∀ u ∈ D.clean A e, joinEntry e u.first ∈ row L e.2 := by
    intro u hu
    exact (mem_row _ _ _).mpr ⟨square_subset _ _ (h.written hu (by simp [added])),rfl⟩
  apply le_trans (freq_mem_le _ _ _ _ hp (x := 2 / (t * ζ^2 * size L j)) ?_)
  · simp only [div_eq_mul_inv,mul_inv]
    exact le_of_eq (by ring)
  intro i
  apply hs.first_rate _ (mul_pos (mul_pos ht (pow_pos hz _)) (size_pos L j)) h.left
  intro u hu hi v hv' hk
  have he := congrArg Prod.fst (hi.trans hk.symm)
  exact hm.inj_fst hv (h.in_M hu).1 (h.in_M hv').1 he

theorem Built.outer_col (h : Built D A M j e t ζ ζ') (hs : Stock D A e)
    (hm : matching L M) (hv : M ⊆ entries L) (ht : 0 < t) (hw : 0 < ζ') :
    freq (D.clean A e) (fun u => joinEntry u.last e ∈ U) ≤
      2 / (t * ζ'^2) * entryMass L (U ∩ col L e.1) := by
  have ha : col L e.1 ⊆ square L j := by
    have hb := line_square L (.inr e.1)
    change col L e.1 ⊆ square L (L.slot e.1) at hb
    rwa [((mem_square L _ _).mp h.anchor).1] at hb
  rw [mass_of_subset L (Finset.inter_subset_right.trans ha)]
  have hp : ∀ u ∈ D.clean A e, joinEntry u.last e ∈ col L e.1 := by
    intro u hu
    exact (mem_col _ _ _).mpr ⟨square_subset _ _ (h.written hu (by simp [added])),rfl⟩
  apply le_trans (freq_mem_le _ _ _ _ hp (x := 2 / (t * ζ'^2 * size L j)) ?_)
  · simp only [div_eq_mul_inv,mul_inv]
    exact le_of_eq (by ring)
  intro i
  apply hs.last_rate _ (mul_pos (mul_pos ht (pow_pos hw _)) (size_pos L j)) h.right
  intro u hu hi v hv' hk
  have he := congrArg Prod.snd (hi.trans hk.symm)
  exact hm.inj_snd hv (h.in_M hu).2.2 (h.in_M hv').2.2 he

/-- For either interior entry both the center and a side are determined. -/
theorem Built.inner_rate (h : Built D A M j e t ζ ζ') (hs : Stock D A e)
    (hm : matching L M) (hv : M ⊆ entries L) (ht : 0 < t) (hz : 0 < ζ) (hw : 0 < ζ') :
    freq (D.clean A e) (fun u => joinEntry u.first u.mid ∈ U ∨ joinEntry u.mid u.last ∈ U)
      ≤ 4 / (t * min ζ ζ' ^ 2)^2 * (entryMass L (U ∩ square L j) / size L j) := by
  have ha : ∀ u ∈ D.clean A e, joinEntry u.first u.mid ∈ square L j :=
    fun u hu => h.written hu (by simp [added])
  have hb : ∀ u ∈ D.clean A e, joinEntry u.mid u.last ∈ square L j :=
    fun u hu => h.written hu (by simp [added])
  let z := t * min ζ ζ' ^ 2 * size L j
  have hp : 0 < z := mul_pos (mul_pos ht (pow_pos (lt_min hz hw) _)) (size_pos L j)
  obtain ⟨hl,hc,hr⟩ := h.common_size ht hz hw
  have h₁ : ∀ i, freq (D.clean A e) (fun u => joinEntry u.first u.mid = i) ≤ 2 / z^2 := by
    intro i
    apply hs.left_rate _ _ (pow_pos hp _) (by
      rw [sq]; exact mul_le_mul hl hc hp.le (Nat.cast_nonneg _))
    · intro u hu hi v hv' hk
      have he := congrArg Prod.snd (hi.trans hk.symm)
      exact hm.inj_snd hv (h.in_M hu).1 (h.in_M hv').1 he
    · intro u hu hi v hv' hk
      have he := congrArg Prod.fst (hi.trans hk.symm)
      exact hm.inj_fst hv (h.in_M hu).2.1 (h.in_M hv').2.1 he
  have h₂ : ∀ i, freq (D.clean A e) (fun u => joinEntry u.mid u.last = i) ≤ 2 / z^2 := by
    intro i
    apply hs.right_rate _ _ (pow_pos hp _) (by
      rw [sq]; exact mul_le_mul hr hc hp.le (Nat.cast_nonneg _))
    · intro u hu hi v hv' hk
      have he := congrArg Prod.fst (hi.trans hk.symm)
      exact hm.inj_fst hv (h.in_M hu).2.2 (h.in_M hv').2.2 he
    · intro u hu hi v hv' hk
      have he := congrArg Prod.snd (hi.trans hk.symm)
      exact hm.inj_snd hv (h.in_M hu).2.1 (h.in_M hv').2.1 he
  apply le_trans (freq_or (freq_mem_le _ _ _ _ ha h₁) (freq_mem_le _ _ _ _ hb h₂))
  rw [mass_of_subset L (j := j) Finset.inter_subset_right]
  simp only [z,div_eq_mul_inv,mul_inv,← inv_pow]
  exact le_of_eq (by ring)

theorem Built.hit_rate (h : Built D A M j e t ζ ζ') (hs : Stock D A e)
    (hm : matching L M) (hv : M ⊆ entries L) (ht : 0 < t) (hz : 0 < ζ) (hw : 0 < ζ')
    (U : Finset (P × X)) :
    freq (D.clean A e) (fun u => (U ∩ added e u).Nonempty) ≤
      2 / (t * ζ^2) * entryMass L (U ∩ row L e.2) +
      2 / (t * ζ'^2) * entryMass L (U ∩ col L e.1) +
      4 / (t * min ζ ζ' ^ 2)^2 * (entryMass L (U ∩ square L j) / size L j) := by
  apply le_trans _ (freq_or (freq_or (h.outer_row hs hm hv ht hz)
    (h.outer_col hs hm hv ht hw)) (h.inner_rate hs hm hv ht hz hw))
  apply freq_mono
  rintro u _ ⟨i,hi⟩
  obtain ⟨hu,ha⟩ := Finset.mem_inter.mp hi
  simp only [added,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact .inl (.inl hu)
  · exact .inr (.inl hu)
  · exact .inr (.inr hu)
  · exact .inl (.inr hu)

end Papers.Paper01.Arrays
