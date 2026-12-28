module

public import Papers.Paper01.KimLiu.GuestNeighborhood

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- A linear number of choices remains after a small partial embedding. -/
structure Spacious {W : Type} [Fintype W] (G : SimpleGraph W) (d L l K : ℕ) : Prop where
  many : 0 < l
  scale : Fintype.card W ≤ K*l
  ground : l ≤ Fintype.card W
  common : ∀ Z : Finset W, Z.card ≤ L → ∀ T : Finset W, T.card ≤ d →
    l ≤ (commonIn G T (Finset.univ \ Z)).card

variable {V W J : Type} {H : SimpleGraph V} {G : SimpleGraph W}
  {U S T A B C : Finset V} {Z X Y R : Finset W}
  {f g : V → W} {x y z : V} {u v : W} {d n k m l K r : ℕ}
  {I : Finset J} {p : J → ℝ} {a : J → W} {ρ γ μ : ℝ}

variable [Fintype W] {L : ℕ} {R' : J → Finset W}

theorem Spacious.choose (h : Spacious G d L l K) (hz : Z.card ≤ L)
    (hp : ∀ j ∈ I, 0 ≤ p j) (hh : ∀ j ∈ I, (R' j).card ≤ d) :
    ∃ w ∉ Z, ∃ T ⊆ I, (∀ j ∈ T, ∀ v ∈ R' j, G.Adj w v) ∧
      ∑ j ∈ I, p j ≤ (K:ℝ)*∑ j ∈ T, p j := by
  obtain ⟨w,hw,T,ht,hx,he⟩ := weighted_hit
    (Finset.card_pos.mp (h.many.trans_le ((h.common Z hz ∅ (by simp)).trans
      (Finset.card_le_card (fun _ h' => (mem_commonIn.mp h').1))))) h.many
    ((Finset.card_le_univ _).trans h.scale) hp (fun j => commonIn G (R' j) (Finset.univ \ Z))
    (fun _ _ => fun _ h' => (mem_commonIn.mp h').1) (fun j hj => h.common Z hz _ (hh j hj))
  exact ⟨w,(Finset.mem_sdiff.mp hw).2,T,ht,fun j hj => (mem_commonIn.mp (hx j hj)).2,he⟩

theorem spacious_of_miss [DecidableRel G.Adj] (hl : 0 < l) (hk : Fintype.card W ≤ K*l)
    (hn : L + d*m + l ≤ Fintype.card W) (hm : ∀ w S, miss G w S ≤ m) :
    Spacious G d L l K := by
  refine ⟨hl,hk,by omega,fun Z hz T ht => ?_⟩
  have hc := common_lower_uniform G (U := T) (S := Finset.univ \ Z)
    (fun x _ => hm x _)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at hc
  have := Nat.mul_le_mul_right m ht
  omega

omit [Fintype W] in
theorem Placement.put (h : Placement H G S f) (hx : x ∉ S)
    (hu : u ∉ S.image f) (ha : ∀ y ∈ S, H.Adj x y → G.Adj u (f y)) :
    ∃ g, Placement H G (insert x S) g ∧ g x = u ∧ ∀ y ∈ S, g y = f y := by
  let g := Function.update f x u
  have hx' : g x = u := by simp [g]
  have he (y) (hy : y ∈ S) : g y = f y := by
    simp [g,show y ≠ x from fun h => hx (h ▸ hy)]
  exact ⟨g,h.enlarge he (hx'.symm ▸ hu) (by rw [hx'];exact ha),hx',he⟩

end Papers.Paper01.KimLiu
