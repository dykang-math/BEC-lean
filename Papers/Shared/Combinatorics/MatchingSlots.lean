module

public import Papers.Shared.Combinatorics.ListedBijection
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum

@[expose] public section

noncomputable section

namespace Papers.Shared.Rounding

open scoped Classical
variable {I J E : Type*} {r : I → ℕ} {c : J → ℕ} {l : E → I} {d : E → J}

/-- There is one slot for each unit of demand. -/
abbrev Slots (r : I → ℕ) := Σ i, Fin (r i)

theorem slots_card [Fintype I] (r : I → ℕ) :
    Fintype.card (Slots r) = ∑ i, r i := by
  simp [Slots,Fintype.card_sigma]

def slotsIn (r : I → ℕ) (A : Finset I) : Finset (Slots r) :=
  A.sigma (fun _ => Finset.univ)

theorem slotsIn_card (r : I → ℕ) (A : Finset I) :
    (slotsIn r A).card = ∑ i ∈ A, r i := by
  simp [slotsIn,Finset.card_sigma]

/-- An unused edge matches itself. A used edge connects a slot on each side. -/
def allowed (l : E → I) (d : E → J) : Slots r ⊕ E → E ⊕ Slots c → Prop
  | .inl i, .inl e => l e = i.1
  | .inl _, .inr _ => False
  | .inr e, .inl x => x = e
  | .inr e, .inr j => d e = j.1

variable [Fintype E]

def pre (l : E → I) (A : Finset I) := Finset.univ.filter fun e => l e ∈ A

theorem mem_pre {A : Finset I} {e : E} : e ∈ pre l A ↔ l e ∈ A := by
  simp [pre]

/-- All cuts seen by a subset of row slots and a subset of edge nodes. -/
def Cuts (l : E → I) (d : E → J) (r : I → ℕ) (c : J → ℕ) : Prop :=
  ∀ (A : Finset I) (B : Finset E),
    ∑ i ∈ A, r i ≤ (pre l A \ B).card + ∑ j ∈ B.image d, c j

variable [Fintype J]

def options (r : I → ℕ) (c : J → ℕ) (l : E → I) (d : E → J) (x : Slots r ⊕ E) :
    Finset (E ⊕ Slots c) := Finset.univ.filter (allowed l d x)

theorem mem_options {x : Slots r ⊕ E} {y : E ⊕ Slots c} :
    y ∈ options r c l d x ↔ allowed l d x y := by simp [options]

theorem slots_hall (h : Cuts l d r c) (S : Finset (Slots r ⊕ E)) :
    S.card ≤ (S.biUnion (options r c l d)).card := by
  let A := S.toLeft.image Sigma.fst
  let B := S.toRight
  have hrow : S.toLeft ⊆ slotsIn r A :=
    fun x hx => Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_univ _⟩
  have hs : (pre l A ∪ B).disjSum (slotsIn c (B.image d)) ⊆
      S.biUnion (options r c l d) := by
    rw [Finset.disjSum_subset]
    constructor
    · intro e he
      rw [Finset.mem_toLeft,Finset.mem_biUnion]
      rcases Finset.mem_union.mp he with hr|hb
      · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (mem_pre.mp hr)
        exact ⟨.inl i,Finset.mem_toLeft.mp hi,mem_options.mpr he.symm⟩
      exact ⟨.inr e,Finset.mem_toRight.mp hb,mem_options.mpr (show e = e from rfl)⟩
    intro j hj
    obtain ⟨e,he,hj⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hj).1
    exact Finset.mem_toRight.mpr (Finset.mem_biUnion.mpr
      ⟨.inr e,Finset.mem_toRight.mp he,mem_options.mpr hj⟩)
  apply le_trans _ (Finset.card_le_card hs)
  rw [← Finset.card_toLeft_add_card_toRight (u := S),Finset.card_disjSum,slotsIn_card]
  have ha := (Finset.card_le_card hrow).trans_eq (slotsIn_card r A)
  have hb : (pre l A \ B).card + B.card = (pre l A ∪ B).card := by
    rw [← Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right (s₁ := pre l A) (s₂ := B)),
      Finset.union_sdiff_right]
  exact (Nat.add_le_add_right (ha.trans (h A B)) B.card).trans_eq
    (by rw [Nat.add_right_comm,hb])

theorem slots_match [Fintype I] (h : Cuts l d r c) (ht : ∑ i, r i = ∑ j, c j) :
    ∃ e : (Slots r ⊕ E) ≃ (E ⊕ Slots c), ∀ x, allowed l d x (e x) := by
  obtain ⟨g,hg,hg'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (options r c l d)).mp (slots_hall h)
  have hc : Fintype.card (Slots r ⊕ E) = Fintype.card (E ⊕ Slots c) := by
    rw [Fintype.card_sum,Fintype.card_sum,slots_card,slots_card,ht,Nat.add_comm]
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hc⟩),
    fun x => mem_options.mp (hg' x)⟩

end Papers.Shared.Rounding
