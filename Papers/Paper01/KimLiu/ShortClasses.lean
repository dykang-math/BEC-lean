module

public import Papers.Paper01.KimLiu.ExchangeSupply

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Papers.Shared.DenseMatching

variable {W : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {Q : Finset (Marked W)} {b' : Marked W} {D' F : Finset W} {x y : W}

theorem allowed_degree [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (U : Finset W) (x : ↥U) : (allowed G U).degree x + 1 = miss G x.val U := by
  have he : Draws.zone G x.val ∩ U = insert x.val (U.filter (G.Adj x.val)) := by
    ext y
    simp only [Finset.mem_inter,Draws.mem_zone,Finset.mem_insert,Finset.mem_filter]
    have := x.property
    grind
  have hh := degree_allowed G U x
  rw [he,Finset.card_insert_of_notMem (by simp)] at hh
  have := hits_miss G x.val U
  unfold hitsIn at this
  omega

omit [DecidableRel G.Adj] in
theorem few_short_classes {L : Fin (N+e) → ℕ}
    (hc : ∑ i, L i = t*N) (he : ∀ i j, L i ≤ L j + 1) (ht : 0 < t) :
    let F := Finset.univ.filter fun i => L i = t
    F.card ≤ N ∧ N ≤ F.card + t*e := by
  intro F
  have hb (i) : L i ≤ t := by
    by_contra! hn
    have h (j) (_ : j ∈ Finset.univ) : t + (if i = j then 1 else 0) ≤ L j := by
      have := he i j
      split
      · rename_i h; subst j;omega
      omega
    have hh := Finset.sum_le_sum h
    simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,
      Fintype.card_fin,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,hc] at hh
    rw [add_mul,mul_comm N] at hh
    omega

  constructor
  · have hlo : ∑ i ∈ F, L i ≤ ∑ i, L i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
      Finset.sum_const,smul_eq_mul,hc,mul_comm t] at hlo
    exact Nat.le_of_mul_le_mul_right hlo ht
  have hle (i) (_ : i ∈ Finset.univ) :
      L i + 1 ≤ t + (if L i = t then 1 else 0) := by
    have := hb i
    split <;> omega
  have hh := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hc,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,add_mul N e t,mul_comm N t,mul_comm e t] at hh
  change t*N+(N+e)*1 ≤ t*N+t*e+F.card*1 at hh
  omega

/-- Retain the full classes of an equitable coloring of the complement. -/
theorem almost_factor [Fintype W] (hn : 0 < N) (ht : 0 < t) (hu : U.card = t*N)
    (hm : ∀ x ∈ U, miss G x U ≤ N+e) :
    ∃ S ⊆ U, ∃ k, Tiled G t k S ∧ k ≤ N ∧ N ≤ k + t*e := by
  have hd (x : ↥U) : (allowed G U).degree x < N+e :=
    (allowed_degree G U x).le.trans (hm _ x.property)
  obtain ⟨c,hc⟩ := Equitable.equitablyColorable_of_forall_degree_lt (by omega) hd
  let L (i) := (Equitable.fiber c i).card
  let F := Finset.univ.filter fun i => L i = t
  let incl : ↥U ↪ W := ⟨Subtype.val,Subtype.val_injective⟩
  let C (j : ↥F) := (Equitable.fiber c j.val).map incl
  have hn' : ∑ i, L i = t*N := (Equitable.sum_card_fiber c).trans ((Fintype.card_coe _).trans hu)
  obtain ⟨hf,hf'⟩ := few_short_classes hn' hc ht
  have hsub (j : ↥F) : C j ⊆ U := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hy
    exact x.property
  have hdis (i j : ↥F) (h : i ≠ j) : Disjoint (C i) (C j) := by
    refine Finset.disjoint_left.mpr fun y hi hj => ?_
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.disjoint_left.mp (Equitable.disjoint_fiber c
      (show i.val ≠ j.val from fun e => h (Subtype.ext e))) hx (by simpa [C] using hj)
  have hcl (i : ↥F) : G.IsNClique t (C i) := by
    refine G.isNClique_iff.mpr ⟨?_,(Finset.card_map _).trans (Finset.mem_filter.mp i.property).2⟩
    intro x hx y hy hne
    obtain ⟨x,hxi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y,hyi,rfl⟩ := Finset.mem_map.mp hy
    exact Classical.byContradiction fun h =>
      Equitable.isIndepSet_fiber c i.val hxi hyi (fun e => hne (congrArg incl e))
        ((G.compl_adj _ _).mpr ⟨hne,h⟩)
  let S := Finset.univ.biUnion C
  have hS : S ⊆ U := Finset.biUnion_subset.mpr fun i _ => hsub i
  refine ⟨S,hS,F.card,⟨?_,?_⟩,hf,hf'⟩
  · unfold S
    rw [Finset.card_biUnion (fun i _ j _ h => hdis i j h),
      Finset.sum_congr rfl (fun i _ => (hcl i).card_eq),Finset.sum_const,
      Finset.card_univ,Fintype.card_coe,smul_eq_mul]
  obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
  exact family_factor (C := C) (Fintype.card_coe F) (fun i =>
    ⟨Finset.subset_biUnion_of_mem C (Finset.mem_univ i),hcl i⟩) hdis

end Papers.Paper01.KimLiu
