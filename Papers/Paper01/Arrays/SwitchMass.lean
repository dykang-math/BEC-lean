module

public import Papers.Paper01.Arrays.SwitchHit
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

theorem vacancy_sum {α : Type*} [Fintype α] (lines : α → Finset (P × X)) (π : P × X → α)
    (hi : Set.InjOn π (H : Set (P × X))) (h : ∀ e ∈ H, M ∩ lines (π e) = ∅) :
    (∑ i : ↥H, entryMass L (U ∩ lines (π i.val))) ≤ uncoveredMass L lines M U := by
  rw [Finset.sum_coe_sort H (fun e => entryMass L (U ∩ lines (π e)))]
  unfold uncoveredMass
  refine Finset.sum_le_sum_of_injOn (g := fun a => entryMass L (U ∩ lines a)) π hi ?_
    (fun _ _ => le_rfl) (fun _ _ _ => mass_nonneg _ _)
  intro a ha
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h _ he⟩

theorem square_filter (hu : U ⊆ entries L) (j : J) :
    (U.filter fun e => L.slot e.1 = j) = U ∩ square L j := by
  ext e
  rw [Finset.mem_filter,Finset.mem_inter,mem_square]
  exact and_congr_right (fun he => by rw [(mem_entries _ _).mp (hu he), and_self])

theorem sum_square_mass [Fintype J] (hu : U ⊆ entries L) :
    ∑ j, entryMass L (U ∩ square L j) = entryMass L U := by
  simp only [entryMass,← square_filter hu]
  exact Finset.sum_fiberwise U (fun e => L.slot e.1) (fun e => entryWeight L e.1)

/-- Sum a local cost divided by the order of its square. Only the number
of vacant pairs inside that square occurs in the estimate. -/
theorem Fills.sum_rate [Fintype J] (h : Fills L M H)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) {k : ℝ}
    (hk : ∀ j, ((freeRows L M j).card : ℝ) ≤ k * size L j) :
    (∑ i : ↥H, w (L.slot i.val.1) / size L (L.slot i.val.1)) ≤ k * ∑ j, w j := by
  let F := fun e : P × X => w (L.slot e.1) / size L (L.slot e.1)
  rw [Finset.sum_coe_sort H F, ← Finset.sum_fiberwise H (fun e => L.slot e.1) F,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hr : ∀ e ∈ H.filter (fun e => L.slot e.1 = j), F e = w j / size L j := by
    intro e he
    unfold F
    rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_congr rfl hr,square_filter h.valid,Finset.sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (h.local_card j)).trans (hk j))
    (div_nonneg (hw j) (size_pos L j).le))
  rw [mul_assoc,mul_div_cancel₀ _ (size_pos L j).ne']

theorem Fills.inner_sum [Fintype X] [Fintype J] (h : Fills L M H)
    (hr : Retained A (enlarged A T) s ζ ζ' q c₁ c C M) (hg : GraphParameters s ζ ζ' q)
    (hu : U ⊆ entries L) :
    (∑ i : ↥H, entryMass L (U ∩ square L (L.slot i.val.1)) / size L (L.slot i.val.1))
      ≤ C * q * entryMass L U := by
  rw [← sum_square_mass hu]
  exact h.sum_rate (fun j => entryMass L (U ∩ square L j))
    (fun _ => mass_nonneg _ _) (fun j => (hr.free_le hg j).1)

end Papers.Paper01.Arrays
