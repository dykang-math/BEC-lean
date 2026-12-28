module

public import Papers.Shared.GraphTheory.Packing
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace Papers.Paper01.CliqueExample

open Papers.Shared

/-- The left summand consists of b cliques of size d + 1, the right of z isolates. -/
abbrev Points (d b z : ℕ) := (Fin b × Fin (d + 1)) ⊕ Fin z

def family (d b z : ℕ) : SimpleGraph (Points d b z) where
  Adj
    | .inl x, .inl y => x.1 = y.1 ∧ x ≠ y
    | _, _ => False
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact ⟨h.1.symm, h.2.symm⟩
    all_goals exact False.elim h⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact h.2 rfl
    · exact h⟩

instance (d b z : ℕ) : DecidableRel (family d b z).Adj := by
  rintro (x | x) (y | y) <;> simp only [family] <;> infer_instance

abbrev Vertex (d b : ℕ) := Points d b (d - 1)

abbrev graph (d b : ℕ) : SimpleGraph (Vertex d b) := family d b (d - 1)

variable {d b : ℕ}

theorem card_vertex (hd : 1 ≤ d) (b : ℕ) :
    Fintype.card (Vertex d b) = d * b + d + b - 1 := by
  simp only [Vertex, Points, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_add,
    Nat.mul_one, Nat.mul_comm b d]
  omega

theorem card_eq (hd : 1 ≤ d) (hb : 1 ≤ b) :
    Fintype.card (Vertex d b) = Fintype.card (Vertex b d) := by
  rw [card_vertex hd, card_vertex hb, Nat.mul_comm b d]
  omega

theorem card_add_two (hd : 1 ≤ d) (b : ℕ) :
    Fintype.card (Vertex d b) + 2 = (d + 1) * (b + 1) := by
  rw [card_vertex hd, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem card_product_sub_two (hd : 1 ≤ d) (b : ℕ) :
    Fintype.card (Vertex d b) = (d + 1) * (b + 1) - 2 := by
  rw [← card_add_two hd]
  omega

theorem card_diagonal (hd : 1 ≤ d) :
    Fintype.card (Vertex d d) = d ^ 2 + 2 * d - 1 := by
  rw [card_vertex hd, sq, two_mul, add_assoc]

theorem degree_clique (z : ℕ) (i : Fin b) (j : Fin (d + 1)) :
    (family d b z).degree (.inl (i, j)) = d := by
  let f : Fin (d + 1) → Points d b z := fun k => .inl (i, k)
  have hf : Function.Injective f := by
    intro k l h
    simpa [f] using h
  have he : (family d b z).neighborFinset (.inl (i, j)) =
      (Finset.univ.erase j).image f := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨a, k⟩ | v
    · simp [family, f, eq_comm]
      grind
    · simp [family, f]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, Finset.card_image_of_injective _ hf]
  simp

theorem degree_isolated {z : ℕ} (d b : ℕ) (i : Fin z) :
    (family d b z).degree (.inr i) = 0 := by
  apply ((family d b z).degree_eq_zero _).mpr
  rintro (x | x) h <;> exact h

theorem maxDegree_family (d z : ℕ) (hb : 1 ≤ b) : (family d b z).maxDegree = d := by
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (⟨i, j⟩ | i)
    · exact (degree_clique z i j).le
    · rw [degree_isolated]
      exact Nat.zero_le _
  · let i : Fin b := ⟨0, hb⟩
    exact (degree_clique z i (0 : Fin (d + 1))).symm.le.trans
      ((family d b z).degree_le_maxDegree _)

theorem maxDegree (d : ℕ) (hb : 1 ≤ b) : (graph d b).maxDegree = d :=
  maxDegree_family d (d - 1) hb

theorem degree_product (hd : 1 ≤ d) (hdb : d ≤ b) :
    ((graph d b).maxDegree + 1) * ((graph b d).maxDegree + 1) =
      Fintype.card (Vertex d b) + 2 := by
  rw [maxDegree d (hd.trans hdb), maxDegree b hd, card_add_two hd]

/-- A cell, a source isolate, or a target isolate, in that order. -/
abbrev Slot (d b : ℕ) := (Fin b × Fin d) ⊕ Fin (d - 1) ⊕ Fin (b - 1)

def slot (e : Vertex d b ≃ Vertex b d) : Vertex d b → Slot d b
  | .inr i => .inr (.inl i)
  | .inl x =>
    match e (.inl x) with
    | .inl y => .inl (x.1, y.1)
    | .inr j => .inr (.inr j)

theorem slot_injective {e : Vertex d b ≃ Vertex b d}
    (he : IsPacking (graph d b) (graph b d) e) : Function.Injective (slot e) := by
  rintro (x | i) (y | j) h
  · cases hx : e (.inl x) with
    | inl u =>
      cases hy : e (.inl y) with
      | inl v =>
        simp only [slot, hx, hy, Sum.inl.injEq, Prod.mk.injEq] at h
        by_contra hne
        have huv : u ≠ v := fun huv => hne (e.injective (hx.trans (huv ▸ hy.symm)))
        apply he (.inl x) (.inl y) ⟨h.1, fun hxy => hne (congrArg Sum.inl hxy)⟩
        rw [hx, hy]
        exact ⟨h.2, huv⟩
      | inr j => simp [slot, hx, hy] at h
    | inr i =>
      cases hy : e (.inl y) with
      | inl v => simp [slot, hx, hy] at h
      | inr j =>
        simp [slot, hx, hy] at h
        exact e.injective (hx.trans (h ▸ hy.symm))
  · cases hx : e (.inl x) <;> simp [slot, hx] at h
  · cases hy : e (.inl y) <;> simp [slot, hy] at h
  · simpa [slot] using h

theorem card_slot_add_one (hd : 1 ≤ d) (hb : 1 ≤ b) :
    Fintype.card (Slot d b) + 1 = Fintype.card (Vertex d b) := by
  rw [card_vertex hd]
  simp only [Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm b d]
  omega

theorem not_packs (hd : 1 ≤ d) (hdb : d ≤ b) : ¬ Packs (graph d b) (graph b d) := by
  rintro ⟨e, he⟩
  have h := Fintype.card_le_of_injective (slot e) (slot_injective he)
  exact Nat.not_succ_le_self _ ((card_slot_add_one hd (hd.trans hdb)).le.trans h)

theorem arbitrarily_large (hd : 1 ≤ d) (N : ℕ) :
    ∃ b ≥ d, N ≤ Fintype.card (Vertex d b) ∧ ¬ Packs (graph d b) (graph b d) := by
  refine ⟨d + N, by omega, ?_, not_packs hd (by omega)⟩
  rw [card_vertex hd]
  omega

/- Adding one isolate on each side lets us use every table cell. -/

theorem card_with_extra_isolate (hd : 1 ≤ d) (b : ℕ) :
    Fintype.card (Points d b d) = Fintype.card (Vertex d b) + 1 := by
  simp only [Vertex, Points, Fintype.card_sum, Fintype.card_fin]
  omega

theorem degree_product_with_extra_isolate (hd : 1 ≤ d) (hdb : d ≤ b) :
    ((family d b d).maxDegree + 1) * ((family b d b).maxDegree + 1) =
      Fintype.card (Points d b d) + 1 := by
  rw [maxDegree_family d d (hd.trans hdb), maxDegree_family b b hd,
    card_with_extra_isolate hd, ← card_add_two hd]

/-- Position zero goes to an isolate, and each other position names a target clique. -/
def transpose : Points d b d → Points b d b
  | .inl (i, j) => Fin.cases (.inr i) (fun k => .inl (k, i.succ)) j
  | .inr k => .inl (k, 0)

theorem transpose_inverse : Function.LeftInverse (transpose (d := b) (b := d))
    (transpose (d := d) (b := b)) := by
  rintro (⟨i, j⟩ | k)
  · cases j using Fin.cases <;> simp [transpose]
  · simp [transpose]

theorem packs_with_extra_isolate (d b : ℕ) : Packs (family d b d) (family b d b) := by
  refine ⟨⟨transpose, transpose, transpose_inverse, transpose_inverse⟩, ?_⟩
  rintro (⟨i, j⟩ | x) (⟨k, l⟩ | y) h
  · change i = k ∧ (i, j) ≠ (k, l) at h
    obtain ⟨rfl, hne⟩ := h
    change ¬ (family b d b).Adj (transpose (.inl (i, j))) (transpose (.inl (i, l)))
    cases j using Fin.cases <;> cases l using Fin.cases <;> simp [transpose, family]
  all_goals exact False.elim h

end Papers.Paper01.CliqueExample
