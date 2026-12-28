module

public import Papers.Paper01.KimLiu.TransferChoice

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- The edge reservation indexed by transfer rows. Empty entries are filled
    later from the large last cell. -/
structure Booking {W I J : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (c : W → Option I) (t a : ℕ) (src : J → Option I) (E : J → Finset W) : Prop where
  seed : ∀ j, quota t (src j) = 1 → Seed G c a (src j) 2 (E j)
  skip : ∀ j, quota t (src j) ≠ 1 → E j = ∅
  disjoint : (Set.univ : Set J).PairwiseDisjoint E




variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
  (L : Transfers c d t m a N f src dst)

include P L

theorem Profile.row_edges (i : Option I) (hi : quota t i = 1) :
    ∃ E : ↥(cell src i) → Finset W, (∀ j, Seed G c a i 2 (E j)) ∧
      (Set.univ : Set ↥(cell src i)).PairwiseDisjoint E := by
  have hh := L.reserve i hi
  have hb := (Finset.card_le_univ (cell src i)).trans L.length
  have hb' := P.scale.chain.2.2.2.1
  rw [mul_assoc] at hb'
  have := P.scale.chain.2.2.2.2.1
  obtain ⟨E,he,hd⟩ := P.reserve (i := i) (k := (cell src i).card)
    (by by_cases h₀ : 0 < (cell src i).card
        · have := hh h₀; omega
        omega) hh
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe (cell src i))
  exact ⟨E ∘ e,fun j => he _,fun _ _ _ _ ne =>
    hd (Set.mem_univ _) (Set.mem_univ _) (e.injective.ne ne)⟩

theorem Profile.booking : ∃ E, Booking G c t a src E := by
  have each (i : Option I) : ∃ E : ↥(cell src i) → Finset W,
      (∀ j, quota t i = 1 → Seed G c a i 2 (E j)) ∧
      (∀ j, quota t i ≠ 1 → E j = ∅) ∧
      (Set.univ : Set ↥(cell src i)).PairwiseDisjoint E := by
    by_cases hi : quota t i = 1
    · obtain ⟨E,he,hd⟩ := P.row_edges L i hi
      exact ⟨E,fun j _ => he j,fun _ h => (h hi).elim,hd⟩
    exact ⟨fun _ => ∅,fun _ h => (hi h).elim,fun _ _ => rfl,fun _ _ _ _ _ => by simp⟩
  choose F h h' hd using each
  let j' (j : J) : ↥(cell src (src j)) := ⟨j,mem_cell.mpr rfl⟩
  let E (j : J) := F (src j) (j' j)
  have hsub (j) : E j ⊆ cell c (src j) := by
    by_cases he : quota t (src j) = 1
    · exact (h _ (j' j) he).sub
    rw [show E j = ∅ from h' _ (j' j) he]
    exact Finset.empty_subset _
  refine ⟨E,fun j => h _ (j' j),fun j => h' _ (j' j),fun j _ k _ hn => ?_⟩
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have he := (mem_cell.mp (hsub j hv)).symm.trans (mem_cell.mp (hsub k hw))
  let q : ↥(cell src (src j)) := ⟨k,mem_cell.mpr he.symm⟩
  have heq : E k = F (src j) q := by
    dsimp only [E,j',q]
    congr 1
    · exact he.symm
    · exact Subtype.heq_iff_coe_eq (by simp [he]) |>.mpr rfl
  exact Finset.disjoint_left.mp (hd (src j) (Set.mem_univ (j' j)) (Set.mem_univ q)
    (fun e => hn (congrArg Subtype.val e))) hv (heq ▸ hw)

omit L in
theorem Profile.quota_pos (i : Option I) : 0 < quota t i := by
  cases i with
  | some _ => exact Nat.succ_pos _
  | none => exact P.last

include F in
theorem Profile.all_balances (i : Option I) :
    (cell c i).card + (cell dst i).card =
      N * quota t i + f i + (cell src i).card := by
  cases i with
  | some i => simpa only [quota,mul_one] using L.balance i
  | none =>
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => L.balance i
    have h₁ := cell_sum c
    have h₂ := cell_sum src
    have h₃ := cell_sum dst
    have h₄ := F.order
    rw [Fintype.sum_option] at h₁ h₂ h₃ h₄
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
    rw [← P.total,add_mul] at h₄
    rw [quota,mul_comm N t]
    omega

omit L P [Fintype I] in
theorem Booking.card (b : Booking G c t a src E) :
    (Finset.univ.biUnion E).card ≤ 2*Fintype.card J := by
  apply Finset.card_biUnion_le.trans
  have he (j : J) (_ : j ∈ Finset.univ) : (E j).card ≤ 2 := by
    by_cases hs : quota t (src j) = 1
    · exact (b.seed j hs).size.le
    simp [b.skip _ hs]
  simpa [mul_comm] using Finset.sum_le_sum he

omit L P [Fintype I] in
theorem Booking.away (b : Booking G c t a src E) (ht : 2 ≤ t)
    (hr : R ⊆ cell c none) : Disjoint R (Finset.univ.biUnion E) := by
  refine Finset.disjoint_left.mpr fun x hx he => ?_
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
  by_cases hs : quota t (src j) = 1
  · have := (mem_cell.mp ((b.seed j hs).sub hj)).symm.trans (mem_cell.mp (hr hx))
    rw [this,quota] at hs
    omega
  simp [b.skip _ hs] at hj

end Papers.Paper01.KimLiu
