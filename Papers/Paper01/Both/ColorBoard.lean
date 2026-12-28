module

public import Papers.Paper01.Both.Bans
public import Papers.Paper01.PaletteStatements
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

variable {V W : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


open Papers.Shared.Relabel Table Coloring

variable {O : ↥f.Z → ↥g.Z → Prop} {t : ↥f.Z → ℕ}
variable {u : ↥g.Z → ℕ} {i r : ↥f.Z} {j : ↥g.Z}


variable {b₀ : ↥g.Z → Finset f.Node} {d₀ : ↥f.Z → Finset g.Node}
  {S : V → Finset (Finset V)} {T : W → Finset (Finset W)}

/-- The family constructed on the second graph is small in terms
of the first width, even if the second width is much larger. -/
theorem Board.test_card (h : Board k n ε β f g) (ht : Ordered g T) :
    (g.tests T).card ≤ 10*(D G)^2 := by
  have hd : (0:ℕ) < D G := Nat.succ_pos _
  have hp : g.Z.card ≤ 2 * D G := by
    have hx := h.swap.few
    rw [Fintype.card_coe,width] at hx
    exact_mod_cast hx
  have hn : Fintype.card W ≤ 2 * D F * D G := by
    rw [h.card']
    have hx := h.swap.order_le
    rw [width,width,← mul_assoc] at hx
    exact_mod_cast hx
  exact (ht.count hd hn hp).trans (Nat.mul_le_mul_right _ (by decide : 6 ≤ 10))

theorem Balanced.color (m : Balanced β f g O t) (h : Board k n ε β f g)
    (hk : k = D G ∨ k = D F) (hp : PaletteAt k (ε^100/4) β) (ht : Ordered g T)
    {B : g.Node → ↥f.Z → Prop} (hb : Bans β f g B) :
    Solvable k g.graph f.links t (g.tests T) B := by
  apply hp
  refine m.problem h hk (h.first.link_max h.range.scale) (h.test_card ht) ?_
    (fun _ hz => ht.test_size h.second.toCandidates h.range.scale hz) hb
  exact ht.test_frequency h.second.toCandidates h.range.scale

theorem Board.two_colors (h : Board k n ε β f g) (hk : k = D G ∨ k = D F)
    (hp : PaletteAt k (ε^100/4) β) (ho : Fintype.card f.Node ≤ Fintype.card g.Node)
    (m : Balanced β f g O t) (r : Balanced β g f (Function.swap O) u)
    (hs : Ordered f S) (ht : Ordered g T) :
    ∃ b₀ d₀, Solution k f.graph g.links u (f.tests S) (fun _ _ => False) b₀ ∧
      Solution k g.graph f.links t (g.tests T) (barred f g b₀ t) d₀ := by
  obtain ⟨b₀,hb⟩ := r.color h.swap hk.symm hp hs (no_bans g f h.range.beta.le)
  obtain ⟨d₀,hd⟩ := m.color h hk hp ht (h.bans hb.toSplit m r ho)
  exact ⟨b₀,d₀,hb,hd⟩

end Papers.Paper01.Both
