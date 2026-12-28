module

public import Papers.Paper01.Both.OpenMargins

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


open Papers.Shared.Rounding Tables Table Coloring

variable {O : ↥f.Z → ↥g.Z → Prop} {t : ↥f.Z → ℕ}

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem row_line (B : Finset (I × J)) (i : I) :
    (line (fun a b => (a,b) ∈ B) i).card = row B i := by
  unfold row
  refine Finset.card_bij (fun j _ => (i,j)) (fun j hj =>
    Finset.mem_filter.mpr ⟨(mem_line (O := fun a b => (a,b) ∈ B) (i:=i)).mp hj,rfl⟩)
    (fun _ _ _ _ he => congrArg Prod.snd he) ?_
  rintro ⟨a,b⟩ hp
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp hp
  change a = i at he
  subst a
  exact ⟨b,(mem_line (O := fun a b => (a,b) ∈ B) (i:=i)).mpr ha,rfl⟩

omit [Fintype J] in
theorem col_line (B : Finset (I × J)) (j : J) :
    (line (Function.swap fun a b => (a,b) ∈ B) j).card = col B j := by
  unfold col
  refine Finset.card_bij (fun i _ => (i,j)) (fun i hi =>
    Finset.mem_filter.mpr ⟨(mem_line (O := Function.swap fun a b => (a,b) ∈ B) (i:=j)).mp hi,rfl⟩)
    (fun _ _ _ _ he => congrArg Prod.fst he) ?_
  rintro ⟨a,b⟩ hp
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp hp
  change b = j at he
  subst b
  exact ⟨a,(mem_line (O := Function.swap fun a b => (a,b) ∈ B) (i:=j)).mpr ha,rfl⟩

/-- Round both directions on the same set of open cells. -/
theorem Board.rounded (h : Board k n ε β f g) :
    ∃ O t u, Near β f g O t ∧ Near β g f (Function.swap O) u := by
  obtain ⟨E,l,v,hv⟩ := h.plan
  obtain ⟨E',l',u,hu⟩ := h.swap.plan
  have hn := h.remaining
  obtain ⟨B,t,d,_,hp,hq⟩ := lemma71 ↥f.Z ↥g.Z n (D G) (D F)
    (Fintype.card f.Node) (Fintype.card g.Node) f.shortfall g.shortfall v u
    h.lower (by omega) h.balance h.swap.balance (fun i => (hv.range i).1)
    (fun j => (hu.range j).1) hv.total hu.total (h.margin_bounds hv) (by
      rw [show n - Fintype.card f.Node - Fintype.card g.Node =
        n - Fintype.card g.Node - Fintype.card f.Node by omega]
      exact h.swap.margin_bounds hu)
  exact ⟨fun i j => (i,j) ∈ B,t,d,h.near hv hp (row_line B),h.swap.near hu hq (col_line B)⟩

end Papers.Paper01.Both
