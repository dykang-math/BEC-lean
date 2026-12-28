module

public import Papers.Paper01.Many.ColumnClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales Table Coloring Papers.Shared.Relabel

variable {k n : ℕ} {ε β α ξ ζ : ℝ}

variable {V W : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


variable {T : V → Finset (Finset V)} {S : Finset f.Node} {A : Finset f.Node}

variable {I : Type} [Fintype I] {t : I → ℕ} {l : ℕ}

variable {ι : ↥g.Z ↪ I} {C : I → Finset ↥S} {b : ↥g.Z → Finset f.Node} {X : Finset V}

theorem UnitSample.columns (u : UnitSample ξ ζ f g T S) (h : Scene k n ε β α ξ f g)
    (a : Accuracy k α ξ ζ) (ho : Ordered f T)
    (e : EvenSpread t S.card) (hc : Fintype.card I = quota ξ f g)
    (p : Solution k (restricted f.graph S) (g.links.map ι) t
      (sampleTests f T S) (fun _ _ => False) C) :
    Columns k α ξ f g T (keep ι C) (unused f (keep ι C)) := by
  refine ⟨keep_painted p.toPartition ι,?_,?_,keep_checks p⟩
  · intro j
    rw [keep_size p.toSplit]
    exact ⟨h.column_min u.size e hc _,h.column_limit u.size e hc _⟩
  intro A ha
  apply u.remaining h a ho ha
  exact fun he => keep_all p.toSplit ι (hc.trans he)

theorem UnitSample.with_colors (u : UnitSample ξ ζ f g T S) (h : Scene k n ε β α ξ f g)
    (ho : Ordered f T) (a : Accuracy k α ξ ζ) (p : PaletteAt k (α^2/4) (2*ζ))
    (hc : Fintype.card I = quota ξ f g) (ι : ↥g.Z ↪ I) :
    ∃ b X, Columns k α ξ f g T b X := by
  obtain ⟨t,e⟩ := spread S.card (show 0 < Fintype.card I from h.quota_pos.trans_eq hc.symm)
  obtain ⟨C,hC⟩ := p ↥S I (restricted f.graph S) (g.links.map ι) t (sampleTests f T S)
    (fun _ _ => False) (u.problem h a ho e hc ι)
  exact ⟨_,_,u.columns h a ho e hc hC⟩

theorem Scene.color_sample (h : Scene k n ε β α ξ f g) (ho : Ordered f T)
    (a : Accuracy k α ξ ζ) (p : PaletteAt k (α^2/4) (2*ζ)) :
    ∃ b X, Columns k α ξ f g T b X := by
  obtain ⟨S,u⟩ := h.unit_sample ho a
  let I := Fin (quota ξ f g)
  have hc : Fintype.card I = quota ξ f g := Fintype.card_fin _
  have hm : Fintype.card ↥g.Z ≤ Fintype.card I := by
    rw [Fintype.card_coe,hc]
    exact le_max_left ..
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hm
  exact u.with_colors h ho a p hc ι

/-- The statement about column colors uses no matching on the column side. -/
theorem change_matching (c : Columns k α ξ f g T b X)
    {g' : Frame F ε} (he : g.Z = g'.Z) :
    ∃ b', Columns k α ξ f g' T b' X := by
  cases g with
  | mk Z M =>
    cases g' with
    | mk Z' M' =>
      change Z = Z' at he
      subst Z'
      exact ⟨b,c.paint,c.sizes,c.uncolored,c.checks.test,c.checks.adjacent⟩

end Papers.Paper01.Many
