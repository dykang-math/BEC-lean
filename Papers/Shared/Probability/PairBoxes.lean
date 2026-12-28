module

public import Papers.Shared.Probability.FullPrescriptions
public import Papers.Shared.Probability.PermutationPrescription
public import Papers.Shared.Probability.FiniteConditioning

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

open PermutationStats

universe u

/-- Two disjoint value types, one for each draw. -/
def Side (X V : Type u) : Bool → Type _
  | false => X
  | true => V

instance sideFintype {X V : Type u} [Fintype X] [Fintype V] :
    ∀ b, Fintype (Side X V b)
  | false => ‹Fintype X›
  | true => ‹Fintype V›

variable {P : Type*} {X V : Type u} [Fintype P] [Fintype X] [Fintype V]

abbrev PairDraw (P : Type*) (X V : Type u) := (P ≃ X) × (P ≃ V)

abbrev bothLists (P : Type*) (X V : Type u) [Fintype X] [Fintype V] (b : Bool) (_ : P) :
    Finset (Side X V b) := Finset.univ

def pairEquiv (P : Type*) (X V : Type u) [Fintype X] [Fintype V] :
    Sample (bothLists P X V) ≃ PairDraw P X V where
  toFun σ := ((σ false).val, (σ true).val)
  invFun z
    | false => ⟨z.1, fun _ => Finset.mem_univ _⟩
    | true => ⟨z.2, fun _ => Finset.mem_univ _⟩
  left_inv σ := by funext b; cases b <;> rfl
  right_inv _ := rfl

def bothPositions (A : Finset P) : Finset (Σ _ : Bool, P) :=
  Finset.univ.sigma fun _ => A

def pairRecord (A : Finset P) (z : PairDraw P X V) :=
  capture ((pairEquiv P X V).symm z) (bothPositions A)

def box (A : Finset P) (z : PairDraw P X V) :=
  prescription A z.1 ×ˢ prescription A z.2

theorem mem_box {A : Finset P} {z w : PairDraw P X V} :
    w ∈ box A z ↔ (∀ p ∈ A, w.1 p = z.1 p) ∧ (∀ p ∈ A, w.2 p = z.2 p) := by
  rw [box, Finset.mem_product, mem_prescription, mem_prescription]

theorem pairRecord_event (A : Finset P) (z : PairDraw P X V) (σ : Sample (bothLists P X V)) :
    σ ∈ event (bothLists P X V) (pairRecord A z) ↔ pairEquiv P X V σ ∈ box A z := by
  rw [pairRecord, capture_event, mem_box]
  constructor
  · intro h
    constructor
    · intro p hp
      exact eq_of_heq (Sigma.mk.inj (h ⟨false,p⟩
        (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hp⟩))).2
    · intro p hp
      exact eq_of_heq (Sigma.mk.inj (h ⟨true,p⟩
        (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hp⟩))).2
  · rintro ⟨h₁,h₂⟩ ⟨b,p⟩ hp
    cases b
    · exact congrArg (Sigma.mk (β := Side X V) false) (h₁ p (Finset.mem_sigma.mp hp).2)
    · exact congrArg (Sigma.mk (β := Side X V) true) (h₂ p (Finset.mem_sigma.mp hp).2)

omit [Fintype P] in
theorem pairRecord_size (A : Finset P) (z : PairDraw P X V) :
    (resources (pairRecord A z)).card = 4 * A.card := by
  rw [pairRecord, capture_card, bothPositions, Finset.card_sigma]
  simp
  omega

theorem both_card (z : PairDraw P X V) (b : Bool) :
    Fintype.card P = Fintype.card (Side X V b) := by
  cases b
  · exact Fintype.card_congr z.1
  · exact Fintype.card_congr z.2

theorem given_univ_card {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Finset Ω) :
    (given Finset.univ).real (A : Set Ω) = (A.card : ℝ) / Fintype.card Ω := by
  rw [given_real Finset.univ_nonempty, Finset.card_univ]
  congr 3
  ext
  simp

theorem pairRecord_weight (A : Finset P) (z : PairDraw P X V) :
    weight (bothLists P X V) (pairRecord A z) =
      (given Finset.univ).real (box A z : Set (PairDraw P X V)) := by
  let e := pairEquiv P X V
  let E := event (bothLists P X V) (pairRecord A z)
  have hv : Valid (bothLists P X V) (pairRecord A z) := capture_valid _ _
  have hf : Full (bothLists P X V) := fun _ _ => rfl
  let : Nonempty (PairDraw P X V) := ⟨z⟩
  let : Nonempty (Sample (bothLists P X V)) := ⟨e.symm z⟩
  let er : E ≃ ↥(box A z) := Equiv.subtypeEquiv e (pairRecord_event A z)
  rw [← event_prob_full hf hv (full_positive hf (both_card z) hv),
    given_univ_card]
  change (law _).real E = _
  rw [law_card, Fintype.card_congr er, Fintype.card_congr e, Fintype.card_coe]

abbrev PairResource (P : Type*) (X V : Type u) :=
  (Σ _ : Bool, P) ⊕ Sigma (Side X V)

/-- A fixed position, or the random position occupied by a fixed value. -/
def Probe (f : PairDraw P X V → P) : Prop :=
  (∃ p, ∀ z, f z = p) ∨ (∃ x, ∀ z, f z = z.1.symm x) ∨ (∃ v, ∀ z, f z = z.2.symm v)

def locate (a : PairResource P X V) (z : PairDraw P X V) : P :=
  (Sum.elim id (tagged ((pairEquiv P X V).symm z)).symm a).2

omit [Fintype P] in
theorem locate_probe (a : PairResource P X V) : Probe (locate a) := by
  rcases a with p|⟨b,v⟩
  · exact Or.inl ⟨p.2, fun _ => rfl⟩
  cases b
  · exact Or.inr (Or.inl ⟨v, fun _ => rfl⟩)
  · exact Or.inr (Or.inr ⟨v, fun _ => rfl⟩)

theorem locate_mem {A : Finset P} {z w : PairDraw P X V} {a : PairResource P X V}
    (ha : a ∈ resources (pairRecord A z)) (hw : w ∈ box A z) :
    locate a w ∈ A := by
  have h := (pairRecord_event A z ((pairEquiv P X V).symm w)).mpr
    (by rwa [Equiv.apply_symm_apply])
  exact (Finset.mem_sigma.mp (capture_resource_position _ _ _ ha h)).2

end Papers.Shared.Listed
