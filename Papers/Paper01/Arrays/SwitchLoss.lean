module

public import Papers.Paper01.Arrays.SwitchMenu
public import Papers.Shared.Probability.FiniteFrequency
import Mathlib.Tactic.Linarith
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

omit [Fintype P] in
theorem Switch.eq_parts (ha : u.first = v.first) (hf : u.mid = v.mid)
    (hb : u.last = v.last) : u = v := by
  cases u
  cases v
  exact Switch.mk.injEq _ _ _ _ _ _ |>.mpr ⟨ha,hf,hb⟩

theorem Built.in_M (h : Built D A M j e t ζ ζ') (hu : u ∈ D.raw) :
    u.first ∈ M ∧ u.mid ∈ M ∧ u.last ∈ M :=
  ⟨(Finset.mem_inter.mp (left_sub (h.choices u hu).2.1)).1,
    (Finset.mem_inter.mp (h.choices u hu).1).1,
    (Finset.mem_inter.mp (right_sub (h.choices u hu).2.2)).1⟩

theorem Built.key_valid (h : Built D A M j e t ζ ζ') (hu : u ∈ D.raw)
    {key : Switch P X → (P × X) × (P × X)}
    (hk : ∀ v, key v ∈ removed v ×ˢ removed v) :
    key u ∈ (M ∩ square L j) ×ˢ (M ∩ square L j) := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hk u)
  exact Finset.mem_product.mpr ⟨(h.choices u hu).old ha,(h.choices u hu).old hb⟩

theorem Built.two_cost (h : Built D A M j e t ζ ζ')
    (hm : matching L M) (hv : M ⊆ entries L)
    (key : Switch P X → (P × X) × (P × X))
    (hk : ∀ v, key v ∈ removed v ×ˢ removed v)
    {bad : Switch P X → Prop}
    (hi : ∀ u v, bad u → bad v → key u = key v → u = v) :
    tally D.raw bad ≤ (size L j : ℝ)^2 := by
  have h₁ := hm.square_card_le hv j
  apply le_trans (tally_injection ((M ∩ square L j) ×ˢ (M ∩ square L j)) key
    (fun _ hu _ => h.key_valid hu hk) (fun u _ hu v _ hv => hi u v hu hv))
  rw [Finset.card_product,Nat.cast_mul,sq]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.cast_le.mpr h₁)

theorem Built.repeat_bound (h : Built D A M j e t ζ ζ')
    (hm : matching L M) (hv : M ⊆ entries L) :
    tally D.raw (fun u => (removed u).card ≠ 3) ≤ 3 * (size L j : ℝ)^2 := by
  have hf : tally D.raw (fun u => u.first = u.mid) ≤ (size L j : ℝ)^2 := by
    apply h.two_cost hm hv (fun u => (u.first,u.last)) (by simp [removed])
    intro u v hu hv he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    exact Switch.eq_parts ha (hu.symm.trans (ha.trans hv)) hb
  have hl : tally D.raw (fun u => u.first = u.last) ≤ (size L j : ℝ)^2 := by
    apply h.two_cost hm hv (fun u => (u.first,u.mid)) (by simp [removed])
    intro u v hu hv he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    exact Switch.eq_parts ha hb (hu.symm.trans (ha.trans hv))
  have hr : tally D.raw (fun u => u.mid = u.last) ≤ (size L j : ℝ)^2 := by
    apply h.two_cost hm hv (fun u => (u.first,u.mid)) (by simp [removed])
    intro u v hu hv he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    exact Switch.eq_parts ha hb (hu.symm.trans (hb.trans hv))
  apply le_trans _ ((tally_or hf (tally_or hl hr)).trans_eq (by ring))
  apply tally_mono
  intro u _ hu
  by_contra! h₁
  apply hu
  simp [removed,h₁.1,h₁.2.1,h₁.2.2]

/-- Freeze two old entries. One new entry is fixed, and on that fiber
the other new entry parametrizes the remaining freedom injectively. -/
theorem Built.clash_cost (h : Built D A M j e t ζ ζ')
    (hm : matching L M) (hv : M ⊆ entries L) (h₄ : A4 A q)
    (key : Switch P X → (P × X) × (P × X))
    (x y : Switch P X → P × X)
    (hk : ∀ v, key v ∈ removed v ×ˢ removed v)
    (hx : ∀ v, x v ∈ added e v) (hy : ∀ v, y v ∈ added e v)
    (hc : ∀ u v, key u = key v → x u = x v)
    (hi : ∀ u ∈ D.raw, ∀ v ∈ D.raw, key u = key v → y u = y v → u = v) :
    tally D.raw (fun u => y u ∈ A.I (x u)) ≤
      (size L j : ℝ)^2 * (q ^ 100 * size L j) := by
  let W := (M ∩ square L j) ×ˢ (M ∩ square L j)
  have hw : (W.card : ℝ) ≤ (size L j : ℝ)^2 := by
    unfold W
    rw [Finset.card_product,Nat.cast_mul,sq]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.cast_le.mpr (hm.square_card_le hv j))
  apply le_trans _ (mul_le_mul_of_nonneg_right hw
    (show 0 ≤ q ^ 100 * (size L j : ℝ) from mul_nonneg (Even.pow_nonneg (by decide) _)
      (Nat.cast_nonneg _)))
  apply tally_fibers W key (fun _ hu _ => h.key_valid hu hk)
  intro k _
  by_cases hex : ∃ u ∈ D.raw, key u = k
  · obtain ⟨u,hu,rfl⟩ := hex
    have hx' := (Finset.mem_inter.mp ((h.choices _ hu).new h.anchor (hx u))).2
    apply le_trans _ (h₄.local_count (square_subset L _ hx') j)
    apply tally_injection _ y
    · intro v hv' hh
      exact Finset.mem_inter.mpr ⟨hc v u hh.2 ▸ hh.1,
        (Finset.mem_inter.mp ((h.choices _ hv').new h.anchor (hy v))).2⟩
    exact fun v hv' h₁ w hw' h₂ => hi v hv' w hw' (h₁.2.trans h₂.2.symm)
  have he : selections D.raw (fun u => y u ∈ A.I (x u) ∧ key u = k) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro v hv'
    exact hex ⟨v,(mem_selections.mp hv').1,(mem_selections.mp hv').2.2⟩
  rw [tally,he,Finset.card_empty,Nat.cast_zero]
  positivity

end Papers.Paper01.Arrays
