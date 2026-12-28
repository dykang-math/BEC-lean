module

public import Papers.Paper01.Bijections.PrepareLines

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {f : Frame G ε} {g : Frame F ε} {b : ↥g.Z → Finset f.Node}
  {d : ↥f.Z → Finset g.Node} {X : Finset V} {Y : Finset W}
  {φ : ↥X ≃ ↥Y} {O : ↥f.Z → ↥g.Z → Prop} {γ' a' : ℝ}

/-- A row pays once for each unit, and one extra seat for each of its own pairs. -/
def Ledger (f : Frame G ε) (g : Frame F ε) (b : ↥g.Z → Finset f.Node)
    (d : ↥f.Z → Finset g.Node) (O : ↥f.Z → ↥g.Z → Prop) :=
  ∀ i, (line O i).card + (d i).card + (chosen f b i).card = (cluster G ε i.val).card

structure Input (ε T : ℝ) (f : Frame G ε) (g : Frame F ε)
    (b : ↥g.Z → Finset f.Node) (d : ↥f.Z → Finset g.Node)
    (φ : ↥X ≃ ↥Y) (O : ↥f.Z → ↥g.Z → Prop) : Prop where
  prior : Partial G F φ
  left : Painted f b X
  right : Painted g d Y
  rows : Ledger f g b d O
  cols : Ledger g f d b (Function.swap O)
  separate : Separate G F ε (chart f b X) (chart g d Y)
  limits : Limits G F ε T (chart f b X) (chart g d Y)
  reverse : Limits F G ε T (chart g d Y) (chart f b X)
  fixed : X.Nonempty → FixedBounds G F ε (chart f b X) (chart g d Y) (blocked G F φ)

structure Ready (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε T : ℝ) (A : Side V I J) (B : Side W J I)
    (φ : ↥A.fixed ≃ ↥B.fixed) (C : I → J → Prop) : Prop where
  prior : Partial G F φ
  rows : Lines G F ε T A B C
  cols : Lines F G ε T B A (Function.swap C)
  fixed : A.fixed.Nonempty → FixedBounds G F ε A B (blocked G F φ)

theorem Ledger.accounts (hl : Ledger f g b d O)
    (ha : Painted f b X) (hb : Painted g d Y) (hf : Candidates f γ a)
    (hg : Candidates g γ' a') (hs : Scale ε γ) (ht : Scale ε γ') :
    Accounts (chart f b X) (chart g d Y) O := by
  intro i
  rw [ha.sent hf hs]
  change _ + (g.lift (d i)).card + _ = (cluster G ε i.val).card + _
  rw [hb.batch_size hg ht]
  have := hl i
  omega

/-- The untrimmed statement implies all the data for the within-part choices. -/
theorem Input.prepare (h : Input ε T f g b d φ O)
    (hf : Candidates f γ a) (hg : Candidates g γ' a') (hs : Scale ε γ) (ht : Scale ε γ') :
    Ready G F ε T ((chart f b X).trim O) ((chart g d Y).trim (Function.swap O))
      φ (cells (chart f b X) (chart g d Y) O) := by
  have he : Exclusive (chart f b X) (chart g d Y) :=
    fun i j hi hj => h.separate i j (occupied_marked hf hs hi) (occupied_marked hg ht hj)
  have hd := h.left.divided hf hs
  have hd' := h.right.divided hg ht
  refine ⟨h.prior,(h.rows.accounts h.left h.right hf hg hs ht).lines hd hd' he
    (h.left.shape hf hs) h.limits h.separate,?_,fun hx => (h.fixed hx).trim O⟩
  rw [← cells_swap]
  exact (h.cols.accounts h.right h.left hg hf ht hs).lines hd' hd he.swap
    (h.right.shape hg ht) h.reverse h.separate.flip

end Papers.Paper01.Table
