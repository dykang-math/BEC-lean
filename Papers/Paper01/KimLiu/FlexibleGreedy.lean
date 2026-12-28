module

public import Papers.Paper01.KimLiu.FlexibleSplit
public import Papers.Paper01.KimLiu.CliqueRestoration

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- Neighborhood demands when placing a vertex in a part.
The last part is processed after all primary parts. -/
def Demand {I W : Type} (c : W → Option I) (t : ℕ) (U : Finset W) : Option I → Prop
  | none => (U.filter fun y => c y = none).card < t
  | some i => ∀ y ∈ U, c y ≠ none ∧ c y ≠ some i

def Room {I W : Type} (G : SimpleGraph W) (c : W → Option I) (d t h : ℕ) : Prop :=
  ∀ (U A : Finset W) i, U.card ≤ d → A.card < h → Demand c t U i →
    ∃ w ∉ A, c w = i ∧ ∀ v ∈ U, G.Adj w v

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I] {H : SimpleGraph V}
  {G : SimpleGraph W} {d t n N : ℕ} {c : W → Option I}

omit [Fintype V] [Fintype I] in
theorem last_vertex {l : V → Option I} {S : Finset V} (hs : S.Nonempty) :
    ∃ x ∈ S, l x = none ∨ ∀ y ∈ S, l y ≠ none := by
  by_cases h : ∃ x ∈ S, l x = none
  · obtain ⟨x,hx,hl⟩ := h
    exact ⟨x,hx,Or.inl hl⟩
  obtain ⟨x,hx⟩ := hs
  exact ⟨x,hx,Or.inr fun y hy he => h ⟨y,hy,he⟩⟩

omit [Fintype W] [Fintype I] in
theorem demand_neighbors [DecidableRel H.Adj] {l : V → Option I}
    (hp : Primary H l)
    (hr : ∀ x, l x = none → ((H.neighborFinset x).filter fun y => l y = none).card < t)
    {S : Finset V} {x : V} (hx : l x = none ∨ ∀ y ∈ S, l y ≠ none)
    {f : V → W} (h : ∀ y ∈ S, c (f y) = l y) :
    Demand c t ((H.neighborFinset x ∩ S).image f) (l x) := by
  cases hi : l x with
  | none =>
    refine lt_of_le_of_lt (le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := f)))
      (hr x hi)
    intro u hu
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hn,hS⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hn,(h y hS).symm.trans he⟩,rfl⟩
  | some i =>
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hn,hS⟩ := Finset.mem_inter.mp hy
    rw [h y hS]
    exact ⟨(hx.resolve_left (by simp [hi])) y hS,
      hp x y ((H.mem_neighborFinset _ _).mp hn) i hi⟩

omit [Fintype W] [Fintype I] in
theorem fill_region [Nonempty W] [DecidableRel H.Adj] {h : ℕ}
    (hg : Room G c d t h) (hd : ∀ x, H.degree x ≤ d) {l : V → Option I}
    (hp : Primary H l)
    (hr : ∀ x, l x = none → ((H.neighborFinset x).filter fun y => l y = none).card < t)
    (Z : Finset W) (hz : Z.card + Fintype.card V ≤ h) (S : Finset V) :
    ∃ f : V → W, Set.InjOn f S ∧ (∀ x ∈ S, f x ∉ Z) ∧ (∀ x ∈ S, c (f x) = l x) ∧
      ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → G.Adj (f x) (f y) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | hne
    · subst S
      exact ⟨fun _ => Classical.arbitrary W,by simp⟩
    obtain ⟨x,hx,hxx⟩ := last_vertex (l := l) hne
    let T := S.erase x
    obtain ⟨f,hf,hout,hl,he⟩ := ih T (Finset.erase_ssubset hx)
    let U := (H.neighborFinset x ∩ T).image f
    let A := Z ∪ T.image f
    have hu : U.card ≤ d := Finset.card_image_le.trans ((Finset.card_le_card
      Finset.inter_subset_left).trans (hd x))
    have ha : A.card < h := by
      have hl' : T.card < Fintype.card V :=
        (Finset.card_lt_card (Finset.erase_ssubset hx)).trans_le (Finset.card_le_univ _)
      exact (Finset.card_union_le _ _).trans_lt ((Nat.add_lt_add_left
        (Finset.card_image_le.trans_lt hl') _).trans_le hz)
    have hu' := demand_neighbors (c := c) hp hr (x := x)
      (hxx.imp_right (fun h y hy => h y (Finset.mem_of_mem_erase hy))) hl
    obtain ⟨w,hw,hwc,hwe⟩ := hg U A (l x) hu ha hu'
    have hwz : w ∉ Z := fun h => hw (Finset.mem_union_left _ h)
    have hwt (y : V) (hy : y ∈ T) : w ≠ f y :=
      fun h => hw (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,hy,h.symm⟩))
    have had (y : V) (hy : y ∈ T) (ha : H.Adj x y) : G.Adj w (f y) :=
      hwe (f y) (Finset.mem_image.mpr ⟨y,Finset.mem_inter.mpr
        ⟨(H.mem_neighborFinset _ _).mpr ha,hy⟩,rfl⟩)
    let g (y : V) := if y = x then w else f y
    have gt (y : V) (hy : y ∈ T) : g y = f y := by simp [g,(Finset.mem_erase.mp hy).1]
    have gx : g x = w := by simp [g]
    rw [show S = insert x T from (Finset.insert_erase hx).symm]
    refine ⟨g,?_,?_,?_,?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu <;>
        rcases Finset.mem_insert.mp hv with rfl | hv
      · rfl
      · rw [gx,gt _ hv] at huv
        exact (hwt _ hv huv).elim
      · rw [gx,gt _ hu] at huv
        exact (hwt _ hu huv.symm).elim
      rw [gt _ hu,gt _ hv] at huv
      exact hf hu hv huv
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rwa [gx]
      rw [gt _ hu]
      exact hout u hu
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rwa [gx]
      rw [gt _ hu]
      exact hl u hu
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu <;>
        rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (huv.ne rfl).elim
      · rw [gx,gt _ hv]
        exact had _ hv huv
      · rw [gx,gt _ hu]
        exact (had _ hu huv.symm).symm
      rw [gt _ hu,gt _ hv]
      exact he u hu v hv huv

end Papers.Paper01.KimLiu
