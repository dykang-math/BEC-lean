module

public import Papers.Paper01.Coloring.SlowPool
public import Papers.Paper01.Coloring.SmallColoring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared.Draws

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {K : ℝ} {m : ℕ} {X Y : Finset V} {u : V → ℕ}

  {H J : Type*} [Fintype H] [Fintype J] {P : SimpleGraph H} [DecidableRel P.Adj]
  {W : Finset H} {w : Watch H V} {Y' : J → Finset H} {k ℓ : ℕ} {R : ℝ}


open Papers.Shared.Reserve

variable {p r : ℕ} {S Z X₀ : Finset H} {D : Fin p → Finset H}

/-- One family before merging the two independent budgets. -/
structure BudgetedGroups (s K : ℝ) (P : SimpleGraph H) (W : Finset H)
    (w : Watch H V) (ℓ : ℕ) (E : J → Finset H) : Prop extends Groups P W ℓ E where
  checked : ∀ j, Checked s K w (E j)
  bound : ∀ x, ((Finset.univ.filter fun j => largeAt s w (E j) x).card:ℝ) ≤
    (s^8)⁻¹*K

omit [Fintype H] [DecidableRel P.Adj] in
theorem Draft.extend_budget (hd : Draft s K P S w m Y') (hl : 2 ≤ level s)
    (hx : ∀ x, (halfCount s w Y' x:ℝ) ≤ (s^8)⁻¹*K) {E : J → Finset H}
    (hg : Groups P W ℓ E) (he : ∀ i, (E i \ Y' i).card ≤ 1) :
    BudgetedGroups s K P W w ℓ E := by
  have hm (i x) (hh : largeAt s w (E i) x) : overHalf s w (Y' i) x :=
    lt_of_not_ge fun hn => not_lt_of_ge (one_extra hl (he i) hn) hh
  refine ⟨hg,fun i => ⟨fun _ ht => one_extra hl (he i) ((hd.checked i).tests _ ht),?_⟩,
    fun x => ?_⟩
  · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hd.checked i).few
    intro x hx'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm i x (Finset.mem_filter.mp hx').2⟩
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hx x)
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm j x (Finset.mem_filter.mp hj).2⟩

theorem ReservedClasses.restore (h : ReservedClasses s K P W w ℓ r D X₀)
    (hl : 3 ≤ ℓ) (ht : 2 ≤ level s)
    (hc : Draft s K P (mainPool W D X₀) w ℓ Y')
    (hy : (unusedPool (mainPool W D X₀) Y').card = ℓ*r) :
    ∃ E : Fin p → Finset H, BudgetedGroups s K P W w ℓ E ∧
      ∀ i j, Disjoint (E i) (Y' j) := by
  let A := unusedPool (mainPool W D X₀) Y'
  have ha : A ⊆ unusedPool W D \ X₀ := Finset.sdiff_subset
  obtain ⟨f,hf⟩ := h.flexible.2.2 A (ha.trans Finset.sdiff_subset) hy
    (Finset.disjoint_left.mpr fun _ hu hv => (Finset.mem_sdiff.mp (ha hv)).2 hu)
  have hn (i) := mem_openSeat.mp (hf i).2
  have hd (i j) : f i ∉ D j := fun hz =>
    (Finset.mem_sdiff.mp (hn i).1).2 (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hz⟩)
  let E := fun i => insert (f i) (D i)
  have hg : Groups P W ℓ E := by
    refine ⟨fun i => ?_,fun i => Finset.insert_subset
      (Finset.mem_sdiff.mp (hn i).1).1 (h.mem i),?_,?_⟩
    · rw [show E i = insert (f i) (D i) from rfl,Finset.card_insert_of_notMem (hd i i),h.size]
      omega
    · intro x i j hi hj
      rcases Finset.mem_insert.mp hi with hi|hi <;> rcases Finset.mem_insert.mp hj with hj|hj
      · exact f.injective (hi.symm.trans hj)
      · exact (hd i j (hi ▸ hj)).elim
      · exact (hd j i (hj ▸ hi)).elim
      exact h.unique hi hj
    · intro i x hx y hy hadj
      rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hadj.ne rfl
      · exact (hn i).2 y hy (mem_zone.mpr (.inr hadj))
      · exact (hn i).2 x hx (mem_zone.mpr (.inr hadj.symm))
      exact h.free i x hx y hy hadj
  refine ⟨E,h.toDraft.extend_budget ht h.limited hg (fun i => ?_),fun i j => ?_⟩
  · refine (Finset.card_le_card (t := {f i}) ?_).trans (by simp)
    intro x hx
    obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp hu).resolve_right hv)
  refine Finset.disjoint_left.mpr fun x hi hj => ?_
  obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp (hc.mem j hj)
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact (Finset.mem_sdiff.mp ((Finset.mem_union.mp (hf i).1).resolve_left hv)).2
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩)
  exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)

end Papers.Paper01.Coloring
