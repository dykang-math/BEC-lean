module

public import Papers.Shared.GraphTheory.PairPartners
public import Papers.Paper01.Coloring.PairReduction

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


open Papers.Shared.DenseMatching

open Papers.Shared
variable {A D U Z : Finset V} {d : ℕ}

/-- Size and internal degree bounds after the new partners have been removed. -/
structure Spacious (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) (A : Finset V) : Prop where
  large : 4096 ≤ k
  size : 3*k ≤ 4*A.card
  inside : ∀ x ∈ A, (zone G x ∩ A).card ≤ k/8

theorem spacious_after (h : DenseMatching.Split G X A D d) (hk : 4096 ≤ k)
    (hd : 31*k ≤ 32*d) (hz : ∀ x, 32*(zone G x).card ≤ 33*k) (hu : U.card ≤ 3) :
    Spacious G k (A \ U) := by
  refine ⟨hk,?_,?_⟩
  · have := h.sizeA
    have := Finset.card_le_card_sdiff_add_card (s := A) (t := U)
    omega
  intro x hx
  have hh : (zone G x ∩ (A \ U)) ∪ D ⊆ zone G x := by
    apply Finset.union_subset Finset.inter_subset_left
    exact fun y hy => mem_zone.mpr (Or.inr (h.cross x (Finset.mem_sdiff.mp hx).1 y hy))
  have hn : Disjoint (zone G x ∩ (A \ U)) D :=
    h.disjoint.mono_left (Finset.inter_subset_right.trans Finset.sdiff_subset)
  have he := Finset.card_le_card hh
  rw [Finset.card_union_of_disjoint hn] at he
  have := h.sizeB
  have := hz x
  omega

theorem Spacious.pair (h : Spacious G k A) (hy : Y.card ≤ 3)
    (he : Even (A \ Y).card) : Paired G (A \ Y) := by
  apply paired_of_dense he
  intro x hx
  have hi := h.inside x (Finset.mem_sdiff.mp hx).1
  have hh : (zone G x ∩ (A \ Y)).card ≤ (zone G x ∩ A).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)
  have := Finset.card_le_card_sdiff_add_card (s := A) (t := Y)
  have := h.large
  have := h.size
  omega

theorem Spacious.replace (ha : Spacious G k A) (hb : Spacious G k D)
    (hd : Disjoint A D) (ho : Odd A.card) (he : Even D.card)
    (hz : 8*Z.card ≤ k) (hm : Odd m) (hm' : m ≤ 3) :
    ∃ Y ⊆ A ∪ D, Y.card = m ∧ Disjoint Y Z ∧
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) ∧ Paired G ((A ∪ D) \ Y) := by
  have hk := ha.large
  have hs := ha.size
  have hc : m*(k/8) ≤ (A \ Z).card := by
    have := Nat.mul_le_mul_right (k/8) hm'
    have := Finset.card_le_card_sdiff_add_card (s := A) (t := Z)
    omega
  obtain ⟨Y,hy,hy',hi⟩ := greedy_local (G := G) (by omega) hc fun x hx =>
    (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)).trans
      (ha.inside _ (Finset.mem_sdiff.mp hx).1)
  have hys := hy.trans Finset.sdiff_subset
  have hyz : Disjoint Y Z := Finset.disjoint_left.mpr fun x hx =>
    (Finset.mem_sdiff.mp (hy hx)).2
  refine ⟨Y,hys.trans Finset.subset_union_left,hy',hyz,hi,?_⟩
  have h₁ : Even (A \ Y).card := by
    rw [Finset.card_sdiff_of_subset hys,hy',Nat.even_iff]
    rw [Nat.odd_iff] at ho hm
    omega
  have h₂ : Even (D \ Y).card := by
    rwa [Finset.sdiff_eq_self_of_disjoint (hd.mono_left hys).symm]
  rw [Finset.union_sdiff_distrib]
  exact (ha.pair (hy'.trans_le hm') h₁).join (hb.pair (hy'.trans_le hm') h₂)
    (hd.mono Finset.sdiff_subset Finset.sdiff_subset)

theorem replace_in_sides (ha : Spacious G k A) (hb : Spacious G k D)
    (hd : Disjoint A D) (ho : Odd (A ∪ D).card)
    (hz : 8*Z.card ≤ k) (hm : Odd m) (hm' : m ≤ 3) :
    ∃ Y ⊆ A ∪ D, Y.card = m ∧ Disjoint Y Z ∧
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) ∧ Paired G ((A ∪ D) \ Y) := by
  rw [Finset.card_union_of_disjoint hd,Nat.odd_iff] at ho
  by_cases h : Odd A.card
  · exact ha.replace hb hd h (by rw [Nat.odd_iff] at h; rw [Nat.even_iff]; omega) hz hm hm'
  rw [Finset.union_comm]
  rw [Nat.odd_iff] at h
  exact hb.replace ha hd.symm (by rw [Nat.odd_iff]; omega) (by rw [Nat.even_iff]; omega) hz hm hm'

/-- First take partners, then move the odd class into the side still odd. -/
theorem repair_cut (h : DenseMatching.Split G X A D d) (hk : 4096 ≤ k)
    (hd : 31*k ≤ 32*d) (hz : ∀ x, 32*(zone G x).card ≤ 33*k)
    (he : X.card = 2*k) (hc : Disjoint Y X) (ho : Odd Y.card)
    (hy : Y.card ≤ 3) (hf : 8*Z.card ≤ k) :
    ∃ F ⊆ X, F.card = Y.card ∧ Disjoint F Z ∧
      (∀ x ∈ F, ∀ y ∈ F, ¬ G.Adj x y) ∧ Paired G ((X ∪ Y) \ F) := by
  obtain ⟨U,hu,hu',hp⟩ := choose_partners (G := G) hc (fun x _ => by have := hz x; omega)
  have ha := spacious_after h hk hd hz (hu'.trans_le hy)
  have hb := spacious_after h.symm hk hd hz (hu'.trans_le hy)
  have hh : (A \ U) ∪ (D \ U) = X \ U := by rw [← Finset.union_sdiff_distrib,h.union]
  have hod : Odd ((A \ U) ∪ (D \ U)).card := by
    rw [hh,Finset.card_sdiff_of_subset hu,hu',he,Nat.odd_iff]
    rw [Nat.odd_iff] at ho
    omega
  have hs := replace_in_sides ha hb
    (h.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset) hod hf ho hy
  rw [hh] at hs
  obtain ⟨F,hF,hsize,hz',hi,hp'⟩ := hs
  refine ⟨F,hF.trans Finset.sdiff_subset,hsize,hz',hi,?_⟩
  have hf' (x) (hx : x ∈ F) : x ∈ X ∧ x ∉ U := Finset.mem_sdiff.mp (hF hx)
  have hdis : Disjoint (Y ∪ U) ((X \ U) \ F) := by
    apply Finset.disjoint_left.mpr
    intro x hx h'
    have ht := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h').1
    exact (Finset.mem_union.mp hx).elim (fun h => Finset.disjoint_left.mp hc h ht.1) ht.2
  have hq : (X ∪ Y) \ F = (Y ∪ U) ∪ ((X \ U) \ F) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    have hfX := hf' x
    have huX : x ∈ U → x ∈ X := fun h => hu h
    have hnc : x ∈ Y → x ∉ X := fun h => Finset.disjoint_left.mp hc h
    tauto
  rw [hq]
  exact hp.join hp' hdis

end Papers.Paper01.Coloring
