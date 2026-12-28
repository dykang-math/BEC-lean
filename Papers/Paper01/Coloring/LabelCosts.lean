module

public import Papers.Paper01.PaletteStatements

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}

/-- A forbidden label at any vertex forbids that label for the entire class. -/
def disallow (B : V → I → Prop) (C : I → Finset V) (i j : I) := ¬ Permitted B C i j

def conflict (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (C : I → Finset V) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ ¬ Compatible s G (C i) (C j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun h' => h.2 ⟨h'.2,h'.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [DecidableRel G.Adj] [DecidableRel Γ.Adj] [Fintype I] [Fintype V] in
theorem Split.lift (hc : Split n C) (S : Finset V) :
    ∃ p : V → I, (∀ x, x ∈ C (p x)) ∧ ∀ i, (∃ x ∈ C i, x ∈ S) → i ∈ S.image p := by
  choose p hp using hc.cover
  exact ⟨p,hp,fun i ⟨x,hx,hs⟩ => Finset.mem_image.mpr ⟨x,hs,hc.unique (hp x) hx⟩⟩

theorem Problem.label_cost (h : Problem s γ β G Γ n T B) (hc : Split n C)
    (hb : 0 ≤ β) (i : I) :
    ((row (disallow B C) i).card:ℝ) ≤ n i * (β*Fintype.card I) ∧
    ((col (disallow B C) i).card:ℝ) ≤ β*Fintype.card V := by
  constructor
  · rw [← hc.card]
    refine cover_size (row B) ?_ (fun x _ => (h.atVertex x).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) hb))
    intro j hj
    have hh := mem_row.mp hj
    unfold disallow Permitted at hh
    push Not at hh
    obtain ⟨x,hx,hf⟩ := hh
    exact ⟨x,hx,mem_row.mpr hf⟩
  obtain ⟨p,_,hp⟩ := hc.lift (col B i)
  apply le_trans _ (image_size p (h.atColor i))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  have hh := mem_col.mp hj
  unfold disallow Permitted at hh
  push Not at hh
  obtain ⟨x,hx,hf⟩ := hh
  exact hp j ⟨x,hx,mem_col.mpr hf⟩

theorem Problem.costs {d g : ℝ} (h : Problem s γ β G Γ n T B) (hc : Split n C)
    (hb : 0 ≤ β)
    (hd : ∀ i, ((row (conflict s G C).Adj i).card:ℝ) ≤ d)
    (hg : ∀ i, (Γ.degree i:ℝ) ≤ g) :
    Costs (disallow B C) (conflict s G C) Γ (topSize n*(β*Fintype.card I)) d g := by
  refine ⟨fun i => (h.label_cost hc hb i).1.trans ?_,
    fun i => (h.label_cost hc hb i).2.trans ?_,hd,fun i => ?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i)))
      (by positivity)
  · have ht : Fintype.card V ≤ Fintype.card I * topSize n := by
      rw [← h.total]
      exact (Finset.sum_le_sum (fun i hi => (Finset.le_sup (f := n) hi :
        n i ≤ topSize n))).trans_eq (by rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,topSize])
    rw [mul_comm (topSize n:ℝ),mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hb
  have he : row Γ.Adj i = Γ.neighborFinset i := by
    ext j
    rw [mem_row,Γ.mem_neighborFinset]
  rw [he,Γ.card_neighborFinset_eq_degree]
  exact hg i

end Papers.Paper01.Coloring
