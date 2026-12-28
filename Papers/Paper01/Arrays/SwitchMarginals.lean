module

public import Papers.Paper01.Arrays.CleanMenu

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats
open Blocks Papers.Shared

variable {P X : Type*} {D : Menu P X} {p : Switch P X → Prop}

def Pins (D : Menu P X) (p : Switch P X → Prop) (x : Switch P X → P × X) :=
  ∀ u ∈ D.raw, p u → ∀ v ∈ D.raw, p v → x u = x v

theorem Pins.at_mid (h : Pins D p Switch.mid)
    {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ f ∈ D.middle, tally D.raw (fun u => p u ∧ u.mid = f) ≤ r) :
    tally D.raw p ≤ r := by
  have hl : ((selections D.raw p).image Switch.mid).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hk
    exact h _ (mem_selections.mp hu).1 (mem_selections.mp hu).2
      _ (mem_selections.mp hv).1 (mem_selections.mp hv).2
  apply le_trans _ (mul_le_of_le_one_left hr (Nat.cast_le_one.mpr hl))
  apply tally_fibers _ Switch.mid
  · exact fun u hu hp => Finset.mem_image_of_mem _ (mem_selections.mpr ⟨hu,hp⟩)
  intro f hf'
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hf'
  exact hf _ (Menu.mem_raw.mp (mem_selections.mp hu).1).1

theorem Pins.left_fiber (h : Pins D p Switch.first) (f : P × X) (hf : f ∈ D.middle) :
    tally D.raw (fun u => p u ∧ u.mid = f) ≤ (D.r : ℝ) := by
  rw [← D.right_card f hf]
  apply tally_injection _ Switch.last
  · intro u hu hh
    rw [← hh.2]
    exact (Menu.mem_raw.mp hu).2.2
  intro u hu hup v hv hvp he
  exact Switch.eq_parts (h u hu hup.1 v hv hvp.1) (hup.2.trans hvp.2.symm) he

theorem Pins.right_fiber (h : Pins D p Switch.last) (f : P × X) (hf : f ∈ D.middle) :
    tally D.raw (fun u => p u ∧ u.mid = f) ≤ (D.l : ℝ) := by
  rw [← D.left_card f hf]
  apply tally_injection _ Switch.first
  · intro u hu hh
    rw [← hh.2]
    exact (Menu.mem_raw.mp hu).2.1
  intro u hu hup v hv hvp he
  exact Switch.eq_parts he (hup.2.trans hvp.2.symm) (h u hu hup.1 v hv hvp.1)

theorem Pins.mid (h : Pins D p Switch.mid) :
    tally D.raw p ≤ (D.l : ℝ) * D.r := by
  apply h.at_mid (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro f hf
  rw [← D.left_card f hf,← D.right_card f hf,← Nat.cast_mul,← Finset.card_product]
  apply tally_injection _ (fun u => (u.first,u.last))
  · intro u hu hh
    rw [← hh.2]
    exact Finset.mem_product.mpr (Menu.mem_raw.mp hu).2
  intro u _ hup v _ hvp he
  exact Switch.eq_parts (Prod.mk.inj he).1 (hup.2.trans hvp.2.symm) (Prod.mk.inj he).2

theorem Pins.first (h : Pins D p Switch.first) :
    tally D.raw p ≤ (D.middle.card : ℝ) * D.r :=
  tally_fibers D.middle Switch.mid (fun _ hu _ => (Menu.mem_raw.mp hu).1) h.left_fiber

theorem Pins.last (h : Pins D p Switch.last) :
    tally D.raw p ≤ (D.middle.card : ℝ) * D.l :=
  tally_fibers D.middle Switch.mid (fun _ hu _ => (Menu.mem_raw.mp hu).1) h.right_fiber

theorem Pins.first_mid (ha : Pins D p Switch.first) (hf : Pins D p Switch.mid) :
    tally D.raw p ≤ (D.r : ℝ) :=
  hf.at_mid (Nat.cast_nonneg _) ha.left_fiber

theorem Pins.last_mid (hb : Pins D p Switch.last) (hf : Pins D p Switch.mid) :
    tally D.raw p ≤ (D.l : ℝ) :=
  hf.at_mid (Nat.cast_nonneg _) hb.right_fiber

end Papers.Paper01.Arrays
