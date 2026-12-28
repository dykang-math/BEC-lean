module

public import Papers.Shared.Probability.ListMargin

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical
variable {X Y : Type*} {f : X → ℝ} {g : Y → ℝ} {P Q : X → Prop} {a b : ℝ}

/-- Uniform mass bound over finite subfamilies, independent of the choice
of witnesses describing the members. -/
def MassBound (f : X → ℝ) (P : X → Prop) (a : ℝ) :=
  ∀ D : Finset X, (∀ d ∈ D, P d) → ∑ d ∈ D, f d ≤ a

theorem MassBound.mono (h : MassBound f P a) (hb : a ≤ b) : MassBound f P b :=
  fun D hD => (h D hD).trans hb

theorem MassBound.sub (h : MassBound f P a) (hq : ∀ d, Q d → P d) : MassBound f Q a :=
  fun D hD => h D fun d hd => hq d (hD d hd)

theorem MassBound.none (h : ∀ d, ¬P d) (ha : 0 ≤ a) : MassBound f P a := by
  intro D hD
  rw [Finset.sum_eq_zero fun d hd => (h d (hD d hd)).elim]
  exact ha

theorem MassBound.single {z : X} (h : ∀ d, P d → d = z) (ha : 0 ≤ a)
    (hf : ∀ d, P d → f d ≤ a) : MassBound f P a := by
  intro D hD
  by_cases he : D.Nonempty
  · obtain ⟨d,hd⟩ := he
    have he' : D = {d} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hd,fun t ht => (h t (hD t ht)).trans (h d (hD d hd)).symm⟩
    have hm := hf d (hD d hd)
    rw [he',Finset.sum_singleton]
    exact hm
  rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
  exact ha

theorem MassBound.union (h : MassBound f P a) (h' : MassBound f Q b) :
    MassBound f (fun x => P x ∨ Q x) (a+b) := by
  intro D hD
  rw [← Finset.sum_filter_add_sum_filter_not D P]
  exact add_le_add (h _ fun _ hd => (Finset.mem_filter.mp hd).2)
    (h' _ fun d hd => (hD d (Finset.mem_filter.mp hd).1).resolve_left
      (Finset.mem_filter.mp hd).2)

/-- Several witnesses may describe the same event. Nonnegativity allows
an upper bound by the sum of the witness budgets. -/
theorem MassBound.cover {s : Finset Y} {R : Y → X → Prop} (hf : ∀ d, 0 ≤ f d)
    (hc : ∀ d, P d → ∃ y ∈ s, R y d)
    (hr : ∀ y ∈ s, MassBound f (R y) (g y)) :
    MassBound f P (∑ y ∈ s, g y) := by
  intro D hD
  have hh := Finset.sum_le_sum (s := s) fun y hy =>
    hr y hy (D.filter (R y)) (fun _ hd => (Finset.mem_filter.mp hd).2)
  simp only [Finset.sum_filter] at hh
  rw [Finset.sum_comm] at hh
  apply le_trans _ hh
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨y,hy,hrd⟩ := hc d (hD d hd)
  exact (ite_eq_left hrd).symm.le.trans
    (Finset.single_le_sum (f := fun y => if R y d then f d else 0)
      (fun _ _ => ite_nonneg (hf d) le_rfl) hy)

theorem MassBound.pull {Q : Y → Prop} (h : MassBound f P a)
    (e : Y → X) (he : Function.Injective e)
    (hp : ∀ y, Q y → P (e y)) (hg : ∀ y, Q y → g y = f (e y)) :
    MassBound g Q a := by
  intro D hD
  have hh := h (D.image e) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hp y (hD y hy))
  rw [Finset.sum_image he.injOn] at hh
  exact (Finset.sum_congr rfl fun y hy => hg y (hD y hy)).le.trans hh

end Papers.Shared.Listed
