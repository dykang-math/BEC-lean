module

public import Papers.Shared.Probability.UniformBijections
public import Papers.Shared.Probability.ResourceGraph

@[expose] public section

noncomputable section

namespace Papers.Shared.Listed

open scoped Classical

structure Assignment {J : Type*} (P V : J → Type*) where
  a : J
  x : P a
  y : V a

variable {J : Type*} {P V : J → Type*} {L : ∀ a, P a → Finset (V a)}
variable {d : Assignment P V} {xs : List (Assignment P V)} {σ τ : Sample L}

def Assignment.pos (d : Assignment P V) : Sigma P := ⟨d.a, d.x⟩

def Assignment.val (d : Assignment P V) : Sigma V := ⟨d.a, d.y⟩

def positions (xs : List (Assignment P V)) := (xs.map Assignment.pos).toFinset

def values (xs : List (Assignment P V)) := (xs.map Assignment.val).toFinset

theorem mem_positions (h : d ∈ xs) : d.pos ∈ positions xs :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem mem_values (h : d ∈ xs) : d.val ∈ values xs :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

/-- Lists are stored newest first. In d :: xs, xs is the entire earlier history. -/
def Valid (L : ∀ a, P a → Finset (V a)) : List (Assignment P V) → Prop
  | [] => True
  | d :: xs => Valid L xs ∧ d.pos ∉ positions xs ∧ d.val ∉ values xs ∧ d.y ∈ L d.a d.x

def Holds (σ : Sample L) (d : Assignment P V) : Prop := (σ d.a).val d.x = d.y

def event (L : ∀ a, P a → Finset (V a)) (xs : List (Assignment P V)) : Set (Sample L) :=
  {σ | ∀ d ∈ xs, Holds σ d}

theorem mem_event_cons :
    σ ∈ event L (d :: xs) ↔ σ ∈ event L xs ∧ Holds σ d := by
  simp [event, and_comm]

variable {ι : Type*}

def graph (F : ι → List (Assignment P V)) : SimpleGraph ι :=
  positionValueGraph (positions ∘ F) (values ∘ F)

theorem graph_adj (F : ι → List (Assignment P V)) (i j : ι) :
    (graph F).Adj i j ↔ i ≠ j ∧
      ((∃ p ∈ positions (F i), p ∈ positions (F j)) ∨
       (∃ v ∈ values (F i), v ∈ values (F j))) :=
  positionValueGraph_adj _ _ _ _

variable [∀ a, Fintype (P a)]

def earlier (xs : List (Assignment P V)) (a : J) : Finset (P a) :=
  Finset.univ.filter fun x => (⟨a, x⟩ : Sigma P) ∈ positions xs

theorem mem_earlier {a : J} {x : P a} :
    x ∈ earlier xs a ↔ (⟨a, x⟩ : Sigma P) ∈ positions xs := by
  simp [earlier]

theorem earlier_card (h : Valid L xs) (a : J) :
    (earlier xs a).card = (xs.filter fun d => decide (d.a = a)).length := by
  induction xs with
  | nil => simp [earlier, positions]
  | cons d xs ih =>
    obtain ⟨b, x, y⟩ := d
    obtain ⟨hv, hn, _⟩ := h
    by_cases e : b = a
    · subst b
      have ha : earlier (⟨a, x, y⟩ :: xs) a = insert x (earlier xs a) := by
        ext z
        simp [mem_earlier, positions, Assignment.pos]
      have hx : x ∉ earlier xs a := fun hx => hn (mem_earlier.mp hx)
      rw [ha, Finset.card_insert_of_notMem hx, ih hv]
      simp
    · have ha : earlier (⟨b, x, y⟩ :: xs) a = earlier xs a := by
        ext z
        simp [mem_earlier, positions, Assignment.pos, Ne.symm e]
      rw [ha, ih hv]
      simp [e]

variable [∀ a, Fintype (V a)]

/-- Only assignments in the current component reduce the denominator. -/
def denom (L : ∀ a, P a → Finset (V a)) (xs : List (Assignment P V))
    (d : Assignment P V) : ℕ :=
  (L d.a d.x).card - (restricted (L d.a)).card - (earlier xs d.a).card

theorem denom_real (hv : Valid L xs) (hd : 0 < denom L xs d) :
    (denom L xs d : ℝ) = ((L d.a d.x).card : ℝ) - (restricted (L d.a)).card -
      (xs.filter fun c => decide (c.a = d.a)).length := by
  unfold denom at hd ⊢
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), earlier_card hv]

def Positive (L : ∀ a, P a → Finset (V a)) : List (Assignment P V) → Prop
  | [] => True
  | d :: xs => Positive L xs ∧ 0 < denom L xs d

def weight (L : ∀ a, P a → Finset (V a)) : List (Assignment P V) → ℝ
  | [] => 1
  | d :: xs => (1 / (denom L xs d : ℝ)) * weight L xs

end Papers.Shared.Listed
