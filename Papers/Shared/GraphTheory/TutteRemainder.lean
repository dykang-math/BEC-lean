module

public import Mathlib.Combinatorics.SimpleGraph.Tutte

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Shared.DenseMatching

open scoped Classical

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {u : Set V} {d : ℕ}

/-- The vertex and graph types in the definition of a Tutte violator. -/
abbrev rest (G : SimpleGraph V) (u : Set V) := ((⊤ : G.Subgraph).deleteVerts u).coe

omit [Fintype V] [DecidableRel G.Adj] in
theorem rest_adj {x y : ((⊤ : G.Subgraph).deleteVerts u).verts} :
    (rest G u).Adj x y ↔ G.Adj x.val y.val := by
  rw [rest,Subgraph.coe_adj,Subgraph.deleteVerts_adj]
  exact ⟨fun h => Subgraph.top_adj.mp h.2.2.2.2,fun h =>
    ⟨x.property.1,x.property.2,y.property.1,y.property.2,Subgraph.top_adj.mpr h⟩⟩

omit [DecidableRel G.Adj] in
theorem rest_order (G : SimpleGraph V) (u : Set V) :
    u.ncard + Nat.card ↥((⊤ : G.Subgraph).deleteVerts u).verts = Fintype.card V := by
  have h : ((⊤ : G.Subgraph).deleteVerts u).verts = uᶜ := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ x,h⟩⟩
  rw [h,Nat.card_coe_set_eq,Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card]

omit [DecidableRel G.Adj] in
theorem rest_parity (he : Even (Fintype.card V)) (h : G.IsTutteViolator u) :
    u.ncard + 2 ≤ (rest G u).oddComponents.ncard := by
  have ho := (rest G u).odd_ncard_oddComponents
  have hh := rest_order G u
  have ht : u.ncard < (rest G u).oddComponents.ncard := h
  rw [Nat.odd_iff,Nat.odd_iff] at ho
  rw [Nat.even_iff] at he
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem outside_reps (G : SimpleGraph V) (u : Set V) :
    ∃ S : Set V, S.ncard = (rest G u).oddComponents.ncard ∧ G.IsIndepSet S := by
  let T := (rest G u).oddComponents
  let f : ↥((⊤ : G.Subgraph).deleteVerts u).verts → V := Subtype.val
  refine ⟨f '' (Quot.out '' T), (Set.ncard_image_of_injective _
    (show Function.Injective f from Subtype.val_injective)).trans
    (ConnectedComponent.Represents.image_out T).ncard_eq,?_⟩
  rintro _ ⟨_,⟨a,_,rfl⟩,rfl⟩ _ ⟨_,⟨b,_,rfl⟩,rfl⟩ hn hab
  have he := ConnectedComponent.sound (rest_adj.mpr (show
    G.Adj (Quot.out a).val (Quot.out b).val from hab)).reachable
  have h1 : (rest G u).connectedComponentMk (Quot.out a) = a := Quot.out_eq a
  have h2 : (rest G u).connectedComponentMk (Quot.out b) = b := Quot.out_eq b
  rw [h1,h2] at he
  exact hn (by rw [he])

theorem component_size (hd : ∀ x, d ≤ G.degree x) (c : (rest G u).ConnectedComponent) :
    d + 1 ≤ u.ncard + c.supp.ncard := by
  obtain ⟨x,hx⟩ := c.nonempty_supp
  let f : ↥((⊤ : G.Subgraph).deleteVerts u).verts → V := Subtype.val
  have hin : insert x.val (G.neighborSet x.val) ⊆ u ∪ f '' c.supp := by
    intro y hy
    rcases hy with h|h
    · subst y
      exact Or.inr ⟨x,hx,rfl⟩
    by_cases hu : y ∈ u
    · exact Or.inl hu
    exact Or.inr ⟨⟨y,Set.mem_univ y,hu⟩,c.mem_supp_of_adj_mem_supp hx (rest_adj.mpr h),rfl⟩
  have h := (Set.ncard_le_ncard hin).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_image_of_injective _ (show Function.Injective f from Subtype.val_injective),
    Set.ncard_insert_of_notMem (show x.val ∉ G.neighborSet x.val from G.notMem_neighborSet_self),← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at h
  exact (Nat.add_le_add_right (hd x.val) 1).trans h

omit [DecidableRel G.Adj] in
theorem components_lower (G : SimpleGraph V) (hd : ∀ c ∈ G.oddComponents, d ≤ c.supp.ncard) :
    G.oddComponents.ncard * d ≤ Nat.card V := by
  let F := G.oddComponents.toFinset
  let A := fun c : G.ConnectedComponent => c.supp.toFinset
  have hp : (F : Set G.ConnectedComponent).PairwiseDisjoint A := by
    intro c _ b _ hne
    exact Finset.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne)
        (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
  calc
    _ = ∑ _c ∈ F, d := by
      simp [F,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    _ ≤ ∑ c ∈ F, (A c).card := by
      refine Finset.sum_le_sum fun c hc => ?_
      simpa [A,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] using
        hd c (Set.mem_toFinset.mp hc)
    _ ≤ _ := by
      rw [← Finset.card_biUnion hp,Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _

/-- A positive deletion would force at least three times the degree bound plus one
vertices. The independence bound controls the other end of the quadratic. -/
theorem empty_violator (he : Even (Fintype.card V)) (hn : Fintype.card V ≤ 3*d)
    (hd : ∀ x, d ≤ G.degree x) (ha : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ d)
    (h : G.IsTutteViolator u) : u = ∅ := by
  have ht := rest_parity he h
  obtain ⟨S,hs,hi⟩ := outside_reps G u
  have hu := ht.trans (hs ▸ ha S hi : (rest G u).oddComponents.ncard ≤ d)
  have hl := components_lower (d := d + 1 - u.ncard) (rest G u)
    fun c _ => Nat.sub_le_iff_le_add'.mpr (component_size hd c)
  have hsize := (Nat.add_le_add_left ((Nat.mul_le_mul_right _ ht).trans hl) u.ncard).trans
    ((rest_order G u).le.trans hn)
  rw [← Set.ncard_eq_zero]
  generalize u.ncard = t at hu hsize ⊢
  by_contra ht0
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hu
  rw [hb,ha,show 1+a+2+b+1-(1+a) = 3+b by omega] at hsize
  nlinarith [Nat.zero_le (a*b)]

/-- Either a perfect matching exists, or there is an odd cut with no crossing edge. -/
theorem matching_or_cut (he : Even (Fintype.card V)) (hn : Fintype.card V ≤ 3*d)
    (hd : ∀ x, d ≤ G.degree x) (ha : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ d) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ∨
    ∃ A : Set V, Odd A.ncard ∧ Odd Aᶜ.ncard ∧ d+1 ≤ A.ncard ∧ d+1 ≤ Aᶜ.ncard ∧
      ∀ x ∈ A, ∀ y ∈ Aᶜ, ¬ G.Adj x y := by
  apply or_iff_not_imp_left.mpr
  rw [tutte]
  intro h
  obtain ⟨u,hu⟩ := not_forall_not.mp h
  have huu := empty_violator he hn hd ha hu
  subst u
  obtain ⟨c,hc⟩ := Set.nonempty_of_ncard_ne_zero
    (show (rest G ∅).oddComponents.ncard ≠ 0 by have := rest_parity he hu; omega)
  let f : ↥((⊤ : G.Subgraph).deleteVerts ∅).verts → V := Subtype.val
  let A := f '' c.supp
  have heq : A.ncard = c.supp.ncard :=
    Set.ncard_image_of_injective _ (show Function.Injective f from Subtype.val_injective)
  have hodd : Odd A.ncard := heq.symm ▸ (show Odd c.supp.ncard from hc)
  have hcomp : Odd Aᶜ.ncard := by
    have hec := Set.ncard_add_ncard_compl A
    rw [Nat.card_eq_fintype_card] at hec
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff] at hodd ⊢
    omega
  have hcut : ∀ x ∈ A, ∀ y ∈ Aᶜ, ¬ G.Adj x y := by
    rintro _ ⟨x,hx,rfl⟩ y hy hxy
    exact hy ⟨⟨y,Set.mem_univ y,Set.notMem_empty y⟩,
      c.mem_supp_of_adj_mem_supp hx (rest_adj.mpr hxy),rfl⟩
  refine ⟨A,hodd,hcomp,?_,?_,hcut⟩
  · rw [heq]
    simpa using component_size hd c
  · obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (show Aᶜ.ncard ≠ 0 by
      rw [Nat.odd_iff] at hcomp
      omega)
    have hin : insert x (G.neighborSet x) ⊆ Aᶜ := by
      rintro y (h|h)
      · exact h.symm ▸ hx
      exact fun hy => hcut y hy x hx (Adj.symm h)
    have hl := Set.ncard_le_ncard hin
    rw [Set.ncard_insert_of_notMem (show x ∉ G.neighborSet x from G.notMem_neighborSet_self),
      ← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hl
    exact (Nat.add_le_add_right (hd x) 1).trans hl

/-- The even-order matching consequence of the half-degree condition. -/
theorem half_degree (he : Even (Fintype.card V))
    (hd : ∀ x, Fintype.card V ≤ 2 * G.degree x) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨d,hd'⟩ := he
  have hm (x) : d ≤ G.degree x := by have := hd x; omega
  have ha (S : Set V) (hi : G.IsIndepSet S) : S.ncard ≤ d := by
    rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    have hs : G.neighborSet x ⊆ Sᶜ := fun y hy hy' => hi hx hy' (Adj.ne hy) hy
    have hl := Set.ncard_le_ncard hs
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hl
    have hc := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card] at hc
    have := hm x
    omega
  refine (matching_or_cut ⟨d,hd'⟩ (by omega) hm ha).resolve_right ?_
  rintro ⟨A,_,_,h₁,h₂,_⟩
  have hh := Set.ncard_add_ncard_compl A
  rw [Nat.card_eq_fintype_card] at hh
  omega

end Papers.Shared.DenseMatching
