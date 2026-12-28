module

public import Papers.Paper01.Both.BanScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


open Papers.Shared.Relabel Table Coloring

variable {O : ↥f.Z → ↥g.Z → Prop} {t : ↥f.Z → ℕ}
variable {u : ↥g.Z → ℕ} {i r : ↥f.Z} {j : ↥g.Z}


variable {b₀ : ↥g.Z → Finset f.Node} {d₀ : ↥f.Z → Finset g.Node}
  {S : V → Finset (Finset V)} {T : W → Finset (Finset W)}

theorem Board.allow_color (h : Board k n ε β f g) (p : Split u b₀)
    (m : Balanced β f g O t) (r : Balanced β g f (Function.swap O) u)
    (ho : Fintype.card f.Node ≤ Fintype.card g.Node) (i : ↥f.Z) :
    ((col (barred f g b₀ t) i).card:ℝ) ≤ β * Fintype.card g.Node := by
  by_cases hi : 0 < t i
  · have hp := pow_pos h.range.beta 3
    have h₁ := mul_pos hp h.count_pos
    have h₂ := mul_pos hp h.swap.count_pos
    apply le_of_mul_le_mul_left _ h₁
    apply le_of_mul_le_mul_left _ h₂
    have hc := mul_le_mul_of_nonneg_left (h.color_cost p r ho t i) h₁.le
    have he := mul_le_mul_of_nonneg_right (m.marked_bound ho hi)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card g.Node))
    have hs := h.swap.nodes_area
    unfold errorRate at hs
    have hj := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (Fintype.card g.Node))
    linarith only [hc,he,hj,sq_nonneg (Fintype.card g.Node:ℝ)]
  have he : col (barred f g b₀ t) i = ∅ :=
    Finset.eq_empty_of_forall_notMem (fun _ hx => hi (mem_col.mp hx).1)
  rw [he,Finset.card_empty,Nat.cast_zero]
  exact mul_nonneg h.range.beta.le (Nat.cast_nonneg _)

theorem Board.bans (h : Board k n ε β f g) (p : Split u b₀)
    (m : Balanced β f g O t) (r : Balanced β g f (Function.swap O) u)
    (ho : Fintype.card f.Node ≤ Fintype.card g.Node) :
    Bans β f g (barred f g b₀ t) := by
  refine ⟨fun x => ?_,h.allow_color p m r ho⟩
  rcases lt_or_ge (Fintype.card g.Node:ℝ) (β^3 * Fintype.card ↥f.Z) with hs|hs
  · rw [m.no_small_ban h ho hs b₀ x,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg h.range.beta.le (le_min h.count_pos.le (Nat.cast_nonneg _))
  apply (h.ban_budget p r t x).trans
  rw [show β^4 * (Fintype.card ↥f.Z:ℝ) = β*(β^3 * Fintype.card ↥f.Z) by ring]
  exact mul_le_mul_of_nonneg_left (le_min
    (mul_le_of_le_one_left h.count_pos.le (pow_le_one₀ h.range.beta.le h.range.beta_one))
    hs) h.range.beta.le

/-- A conflict of marked vertices is prohibited by the second coloring. -/
theorem separate (p : Split t d₀)
    (hq : ∀ i, Permitted (barred f g b₀ t) d₀ i i)
    (X : Finset V) (Y : Finset W) :
    Separate G F ε (chart f b₀ X) (chart g d₀ Y) := by
  rintro i j ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨hx',hf⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy',hg⟩ := Finset.mem_filter.mp hy
  obtain ⟨u,hu,hx''⟩ := Frame.mem_lift.mp hx'
  obtain ⟨v,hv,hy''⟩ := Frame.mem_lift.mp hy'
  apply hq i v hv
  refine ⟨(Finset.card_pos.mpr ⟨v,hv⟩).trans_eq (p.card i),j,?_,y,hy'',hg⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,x,hx'',hf⟩

end Papers.Paper01.Both
