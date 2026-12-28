module

public import Papers.Paper01.Bijections.AllowedLists
public import Papers.Shared.Probability.ListMargin

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

open Papers.Shared.Listed

variable {φ : ↥A.fixed ≃ ↥B.fixed}

/-- The index of each component carries its orientation. -/
def Pos (A : Side V I J) (B : Side W J I) (C : I → J → Prop) : I ⊕ J → Type
  | .inl i => ↥(Slots B C i)
  | .inr j => ↥(Slots A (Function.swap C) j)

def Val (A : Side V I J) (B : Side W J I) : I ⊕ J → Type
  | .inl i => ↥(A.values i)
  | .inr j => ↥(B.values j)

instance instPos (A : Side V I J) (B : Side W J I) (C : I → J → Prop) (a) :
    Fintype (Pos A B C a) := by
  cases a <;> unfold Pos <;> infer_instance

instance instVal (A : Side V I J) (B : Side W J I) (a) :
    Fintype (Val A B a) := by
  cases a <;> unfold Val <;> infer_instance

def lists (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop) :
    ∀ a, Pos A B C a → Finset (Val A B a)
  | .inl i => menu G ε A B C i
  | .inr j => menu F ε B A (Function.swap C) j

theorem Ready.margin (h : Ready G F ε T A B φ C) (he : Room ε T)
    (hw : Wide ε G) (hw' : Wide ε F) : Margin (lists G F ε A B C) 4 := by
  constructor
  · intro a
    cases a with
    | inl i =>
      change Fintype.card ↥(Slots B C i) = Fintype.card ↥(A.values i)
      rw [Fintype.card_coe,Fintype.card_coe,h.rows.count]
    | inr j =>
      change Fintype.card ↥(Slots A (Function.swap C) j) = Fintype.card ↥(B.values j)
      rw [Fintype.card_coe,Fintype.card_coe,h.cols.count]
  intro a
  cases a with
  | inl i => exact h.rows.menu_loss he hw i
  | inr j => exact h.cols.menu_loss he hw' j

abbrev Sampled (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    [DecidableRel F.Adj] (ε : ℝ) (A : Side V I J) (B : Side W J I) (C : I → J → Prop) :=
  Sample (lists G F ε A B C)

def left (σ : Sampled G F ε A B C) : Fill A B C :=
  fun i => (σ (.inl i)).val

def right (σ : Sampled G F ε A B C) : Fill B A (Function.swap C) :=
  fun j => (σ (.inr j)).val

def allowed (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (r : Fill A B C) :=
  ∀ i p x, Placed r i p x → x ∈ choices G ε A i p

theorem sampled_left (σ : Sampled G F ε A B C) : allowed G ε (left σ) := by
  rintro i p x ⟨hp,rfl⟩
  exact (mem_menu (G := G) (ε := ε) (A := A) (B := B) (C := C)
    (i := i) (z := ⟨p,hp⟩) (x := left σ i ⟨p,hp⟩)).mp
      ((σ (.inl i)).property ⟨p,hp⟩)

theorem sampled_right (σ : Sampled G F ε A B C) : allowed F ε (right σ) := by
  rintro j p y ⟨hp,rfl⟩
  exact (mem_menu (G := F) (ε := ε) (A := B) (B := A) (C := Function.swap C)
    (i := j) (z := ⟨p,hp⟩) (x := right σ j ⟨p,hp⟩)).mp
      ((σ (.inr j)).property ⟨p,hp⟩)

end Papers.Paper01.Table
