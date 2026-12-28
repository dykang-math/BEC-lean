module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

variable {I J : Type*} {F : Finset I} {S : Finset J} {n : I → ℕ} {m : J → ℕ} {l : ℕ}

/-- Two consecutive allowed sizes. The mass determines both multiplicities. -/
theorem short_mass (h : ∀ i ∈ F, n i ≤ l ∧ l ≤ n i+1) :
    (∑ i ∈ F, n i) + (F.filter fun i => n i ≠ l).card = l * F.card := by
  have hs : (F.filter fun i => n i ≠ l).card = ∑ i ∈ F, if n i ≠ l then 1 else (0:ℕ) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rw [hs,← Finset.sum_add_distrib,Nat.mul_comm,show F.card*l = ∑ _ ∈ F, l by
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := h i hi
  split <;> omega

theorem layer_counts (h : ∀ i ∈ F, n i ≤ l ∧ l ≤ n i+1)
    (g : ∀ j ∈ S, m j ≤ l ∧ l ≤ m j+1) (hc : F.card = S.card)
    (he : ∑ i ∈ F, n i = ∑ j ∈ S, m j) :
    (F.filter fun i => n i = l).card = (S.filter fun j => m j = l).card ∧
    (F.filter fun i => n i ≠ l).card = (S.filter fun j => m j ≠ l).card := by
  have ha := short_mass h
  rw [he,hc] at ha
  have hb := short_mass g
  have hu := Finset.card_filter_add_card_filter_not (s := F) (fun i => n i = l)
  have hv := Finset.card_filter_add_card_filter_not (s := S) (fun j => m j = l)
  simp only [ne_eq] at ha hb ⊢
  omega

/-- Match the two size layers separately, with no nonemptiness assumptions. -/
theorem match_layers [Fintype J] (h : ∀ i ∈ F, n i ≤ l ∧ l ≤ n i+1)
    (g : ∀ j, m j ≤ l ∧ l ≤ m j+1) (hc : F.card = Fintype.card J)
    (he : ∑ i ∈ F, n i = ∑ j, m j) :
    ∃ e : ↥F ↪ J, ∀ i : ↥F, n i.val = m (e i) := by
  obtain ⟨h₁,h₂⟩ := layer_counts h (S := Finset.univ) (fun j _ => g j)
    (hc.trans Finset.card_univ.symm) he
  let A := F.filter fun i => n i = l
  let B := F.filter fun i => n i ≠ l
  let C := Finset.univ.filter fun j => m j = l
  let D := Finset.univ.filter fun j => m j ≠ l
  let e : ↥A ≃ ↥C := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h₁)
  let f : ↥B ≃ ↥D := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h₂)
  let a (i : ↥F) := if hi : n i.val = l then
    (e ⟨i,Finset.mem_filter.mpr ⟨i.property,hi⟩⟩).val else
    (f ⟨i,Finset.mem_filter.mpr ⟨i.property,hi⟩⟩).val
  have ha (i : ↥F) : n i.val = m (a i) := by
    unfold a
    split
    next hi => exact hi.trans (Finset.mem_filter.mp (e _).property).2.symm
    next hi =>
      let j : ↥B := ⟨i,Finset.mem_filter.mpr ⟨i.property,hi⟩⟩
      have hu := h i i.property
      have hv := g (f j)
      have hn := (Finset.mem_filter.mp (f j).property).2
      change n i.val = m (f j)
      omega
  refine ⟨⟨a,?_⟩,ha⟩
  intro i j hij
  have hu : n i.val = n j.val := (ha i).trans ((congrArg m hij).trans (ha j).symm)
  apply Subtype.ext
  by_cases hi : n i.val = l
  · have hj := hu.symm.trans hi
    simp only [a,hi,hj,↓reduceDIte] at hij
    exact congrArg (fun v : ↥A => v.val) (e.injective (Subtype.ext hij))
  have hj : n j.val ≠ l := fun hj => hi (hu.trans hj)
  simp only [a,hi,hj,↓reduceDIte] at hij
  exact congrArg (fun v : ↥B => v.val) (f.injective (Subtype.ext hij))

end Papers.Shared.Draws
