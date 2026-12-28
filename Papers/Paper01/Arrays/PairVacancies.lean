module

public import Papers.Paper01.Arrays.Retained

@[expose] public section

noncomputable section

namespace Papers.Paper01.Arrays

open scoped Classical
open Papers.Shared.PermutationStats

open Blocks

variable {P X J : Type*} [Fintype P] {L : Layout P X J}
  {T : Finset (Finset (P × X))} {s q ζ ζ' c₁ c C t : ℝ} {d o : ℕ} {A : Problem L}
  {M H : Finset (P × X)} {j : J} {e f g a b : P × X}

theorem matching.inj_fst (h : matching L M) (hv : M ⊆ entries L) :
    Set.InjOn Prod.fst (M : Set (P × X)) := by
  intro e he f hf heq
  exact Finset.card_le_one.mp (h (.inr f.1)) e
    (Finset.mem_inter.mpr ⟨he,(mem_col L _ _).mpr ⟨hv he,heq⟩⟩) f
    (Finset.mem_inter.mpr ⟨hf,(mem_col L _ _).mpr ⟨hv hf,rfl⟩⟩)

theorem matching.inj_snd (h : matching L M) (hv : M ⊆ entries L) :
    Set.InjOn Prod.snd (M : Set (P × X)) := by
  intro e he f hf heq
  exact Finset.card_le_one.mp (h (.inl f.2)) e
    (Finset.mem_inter.mpr ⟨he,(mem_row L _ _).mpr ⟨hv he,heq⟩⟩) f
    (Finset.mem_inter.mpr ⟨hf,(mem_row L _ _).mpr ⟨hv hf,rfl⟩⟩)

theorem matching.square_card_le (h : matching L M) (hv : M ⊆ entries L) (j : J) :
    (M ∩ square L j).card ≤ size L j := by
  apply Finset.card_le_card_of_injOn Prod.fst _ ((h.inj_fst hv).mono
    (show (↑(M ∩ square L j) : Set (P × X)) ⊆ M from fun _ hi => (Finset.mem_inter.mp hi).1))
  exact fun _ hi => (Finset.mem_product.mp (Finset.mem_inter.mp hi).2).1

/-- H pairs all vacant lines. Its entries are indices for the switches;
they need not be allowed. -/
structure Fills (L : Layout P X J) (M H : Finset (P × X)) : Prop where
  valid : H ⊆ entries L
  fst : Set.InjOn Prod.fst (H : Set (P × X))
  snd : Set.InjOn Prod.snd (H : Set (P × X))
  vacant : ∀ e ∈ H, M ∩ row L e.2 = ∅ ∧ M ∩ col L e.1 = ∅
  coverR : ∀ x, M ∩ row L x = ∅ → ∃ e ∈ H, e.2 = x
  coverC : ∀ p, M ∩ col L p = ∅ → ∃ e ∈ H, e.1 = p

abbrev Vacancy (L : Layout P X J) (M : Finset (P × X)) :=
  Σ j, ↥(freeRows L M j)

theorem matching.exists_fills [Fintype J] (h : matching L M) :
    ∃ H, Fills L M H := by
  let f := fun j => Classical.choice (h.pairing j)
  let g : Vacancy L M → P × X := fun a => ((f a.1 a.2).val, a.2.val)
  have xr (a : Vacancy L M) : rowIndex L (g a).2 = a.1 :=
    (mem_rows _ _ _).mp (Finset.mem_filter.mp a.2.property).1
  have pc (a : Vacancy L M) : L.slot (g a).1 = a.1 :=
    (mem_slots _ _ _).mp (Finset.mem_filter.mp (f a.1 a.2).property).1
  let H := Finset.univ.image g
  refine ⟨H,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    exact (mem_entries L _).mpr ((xr a).trans (pc a).symm)
  · intro e he e' he' hd
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp he'
    have heq := (pc a).symm.trans ((congrArg L.slot hd).trans (pc b))
    rcases a with ⟨j,u⟩
    rcases b with ⟨k,v⟩
    change j = k at heq
    subst k
    have : u = v := (f j).injective (Subtype.ext hd)
    rw [this]
  · intro e he e' he' hd
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp he'
    have heq := (xr a).symm.trans ((congrArg (rowIndex L) hd).trans (xr b))
    rcases a with ⟨j,u⟩
    rcases b with ⟨k,v⟩
    change j = k at heq
    subst k
    have : u = v := Subtype.ext hd
    rw [this]
  · intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨(Finset.mem_filter.mp a.2.property).2,
      (Finset.mem_filter.mp (f a.1 a.2).property).2⟩
  · intro x hx
    have hx' : x ∈ freeRows L M (rowIndex L x) :=
      Finset.mem_filter.mpr ⟨(mem_rows _ _ _).mpr rfl,hx⟩
    let a : Vacancy L M := ⟨_,x,hx'⟩
    exact ⟨g a,Finset.mem_image_of_mem _ (Finset.mem_univ a),rfl⟩
  · intro p hp
    let j := L.slot p
    let v : ↥(freeCols L M j) := ⟨p,Finset.mem_filter.mpr ⟨(mem_slots _ _ _).mpr rfl,hp⟩⟩
    let a : Vacancy L M := ⟨j,(f j).symm v⟩
    exact ⟨g a, Finset.mem_image_of_mem _ (Finset.mem_univ a),
      congrArg Subtype.val ((f j).apply_symm_apply v)⟩

theorem Fills.local_card (h : Fills L M H) (j : J) :
    (H ∩ square L j).card ≤ (freeRows L M j).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hb).2,(h.vacant e ha).1⟩
  exact h.snd.mono fun _ he => (Finset.mem_inter.mp he).1

theorem Fills.card_le (h : Fills L M H) (hm : matching L M) (hv : M ⊆ entries L) :
    M.card + H.card ≤ Fintype.card P := by
  have hd : Disjoint (M.image Prod.fst) (H.image Prod.fst) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨f,hf,hfp⟩ := Finset.mem_image.mp hp
    have hh : f ∈ M ∩ col L e.1 :=
      Finset.mem_inter.mpr ⟨hf,(mem_col _ _ _).mpr ⟨hv hf,hfp⟩⟩
    rw [(h.vacant e he).2] at hh
    exact Finset.notMem_empty _ hh
  have ht := Finset.card_le_univ (M.image Prod.fst ∪ H.image Prod.fst)
  rwa [Finset.card_union_of_disjoint hd,Finset.card_image_iff.mpr (hm.inj_fst hv),
    Finset.card_image_iff.mpr h.fst] at ht

theorem Fills.cover_rows (h : Fills L M H) (x : X) :
    ∃ e ∈ M ∪ H, e.2 = x := by
  rcases (M ∩ row L x).eq_empty_or_nonempty with he|⟨e,he⟩
  · obtain ⟨e,he',hx⟩ := h.coverR x he
    exact ⟨e,Finset.mem_union_right _ he',hx⟩
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp he
  exact ⟨e,Finset.mem_union_left _ ha,((mem_row _ _ _).mp hb).2⟩

theorem Fills.cover_cols (h : Fills L M H) (p : P) :
    ∃ e ∈ M ∪ H, e.1 = p := by
  rcases (M ∩ col L p).eq_empty_or_nonempty with he|⟨e,he⟩
  · obtain ⟨e,he',hp⟩ := h.coverC p he
    exact ⟨e,Finset.mem_union_right _ he',hp⟩
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp he
  exact ⟨e,Finset.mem_union_left _ ha,((mem_col _ _ _).mp hb).2⟩

end Papers.Paper01.Arrays
