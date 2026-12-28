module

public import Papers.Paper01.Coloring.SmallColoring
public import Papers.Paper01.ReversedTests

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {m : ℝ}

/-- The complete graph for color i has n i places, possibly none. -/
abbrev Seat (n : I → ℕ) := Σ i, Fin (n i)

def bench (n : I → ℕ) (i : I) : Finset (Seat n) :=
  ({i} : Finset I).sigma fun j => (Finset.univ : Finset (Fin (n j)))

def clubs (n : I → ℕ) : SimpleGraph (Seat n) where
  Adj a b := a.1 = b.1 ∧ a ≠ b
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem seats_card : Fintype.card (Seat n) = ∑ i, n i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

omit [Fintype I] in
theorem bench_card (i : I) : (bench n i).card = n i := by
  rw [bench,Finset.card_sigma,Finset.sum_singleton,Finset.card_univ,Fintype.card_fin]

omit [Fintype I] in
theorem mem_bench {x : Seat n} : x ∈ bench n i ↔ x.1 = i := by
  simp [bench, Finset.mem_sigma]

theorem clubs_bound : (clubs n).maxDegree ≤ topSize n := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro a
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply le_trans (b := (bench n a.1).card)
  · exact Finset.card_le_card (fun x hx => mem_bench.mpr
      (((clubs n).mem_neighborFinset a x).mp hx).1.symm)
  rw [bench_card]
  exact size_le_top n a.1

def occupy (e : Seat n ≃ V) (i : I) := (bench n i).map e.toEmbedding

omit [Fintype I] [Fintype V] in
theorem mem_occupy {e : Seat n ≃ V} {x : V} :
    x ∈ occupy e i ↔ (e.symm x).1 = i := by rw [occupy,Finset.mem_map_equiv,mem_bench]

omit [Fintype I] [Fintype V] in
theorem split_occupy (e : Seat n ≃ V) : Split n (occupy e) := by
  exact ⟨fun i => by rw [occupy,Finset.card_map,bench_card],
    fun x => ⟨_,mem_occupy.mpr rfl⟩, fun _ _ _ hi hj => (mem_occupy.mp hi).symm.trans
      (mem_occupy.mp hj)⟩

def seatsForbidden (n : I → ℕ) (B : V → I → Prop) (a : Seat n) (v : V) := B v a.1

omit [Fintype I] [DecidableRel Γ.Adj] in
theorem of_seats (e : Seat n ≃ V) (he : IsPacking (clubs n) G e)
    (hb : ∀ x, ¬ seatsForbidden n B x (e x))
    (ht : ∀ i, ∀ Z ∈ T, (rectangleHits e (bench n i) Z:ℝ) ≤ level s)
    (ha : ∀ i, ∀ z : Seat n, Γ.Adj i z.1 →
      (rectangleHits e (bench n i) (G.neighborFinset (e z)):ℝ) ≤ level s) :
    Solvable s G Γ n T B := by
  refine ⟨occupy e,⟨⟨split_occupy e,?_,ht⟩,?_,?_⟩⟩
  · intro i x hx y hy hxy
    have hne : e.symm x ≠ e.symm y := fun h => hxy.ne (e.symm.injective h)
    have h' := he _ _ (show (clubs n).Adj (e.symm x) (e.symm y) from
      ⟨(mem_occupy.mp hx).trans (mem_occupy.mp hy).symm,hne⟩)
    exact h' (by simpa)
  · intro i x hx
    have hu := hb (e.symm x)
    rwa [seatsForbidden,e.apply_symm_apply,mem_occupy.mp hx] at hu
  intro i j hij x hx
  have hu := ha i (e.symm x) (by rw [mem_occupy.mp hx]; exact hij)
  rw [e.apply_symm_apply] at hu
  exact hu

end Papers.Paper01.Coloring
