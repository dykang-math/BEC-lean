module

public import Papers.Paper01.KimLiu.FactorFamily
import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared



variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}
variable {ℓ : ℕ} {C : J → Finset W} {Q : Finset (Finset W)}

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
  (V : Remaining G c d t a h N D U k)

omit [Fintype W] in
theorem Factor.extend (b : Factor G U r N) (ha : A.card = N)
    (hb : (r+1)*h ≤ A.card) (hu : Disjoint U A)
    (h₁ : ∀ x ∈ U, miss G x A ≤ h) (h₂ : ∀ y ∈ A, miss G y U ≤ h) :
    Factor G (U ∪ A) (r+1) N := by
  obtain ⟨Q,hq,hQ,hd⟩ := b
  have hcard := (Fintype.card_coe Q).trans hq
  let L (j : ↥Q) := commonIn G j.val A
  have hsub (j : ↥Q) := (hQ _ j.property).1
  have hcl (j : ↥Q) := (hQ _ j.property).2
  have he (i j : ↥Q) (h : i ≠ j) : Disjoint i.val j.val :=
    hd i.property j.property (fun e => h (Subtype.ext e))
  obtain ⟨f,hf,hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp
    (extension_hall (C := fun (j : ↥Q) => j.val) (ha.trans hcard.symm) hb h₁ h₂
      (fun j => ⟨hsub j,(hcl j).card_eq⟩) he)
  have hA (j) := (mem_commonIn.mp (hg j)).1
  have hn (i j : ↥Q) : f i ∉ j.val := fun h => Finset.disjoint_left.mp hu (hsub j h) (hA i)
  refine family_factor (C := fun j : ↥Q => insert (f j) j.val) hcard (fun j => ?_) (fun i j ne => ?_)
  · refine ⟨Finset.insert_subset (Finset.mem_union_right _ (hA j))
      ((hsub j).trans Finset.subset_union_left),G.isNClique_iff.mpr ⟨?_,?_⟩⟩
    · rw [Finset.coe_insert]
      exact (G.isNClique_iff.mp (hcl j)).1.insert fun x hx _ => (mem_commonIn.mp (hg j)).2 x hx
    rw [Finset.card_insert_of_notMem (hn j j),(hcl j).card_eq]
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact (Finset.mem_insert.mp hy).elim (fun e => ne (hf e)) (hn i j)
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact hn j i hx
  exact Finset.disjoint_left.mp (he i j ne) hx hy

/-- Retain only the last cell and the primary cells in L. -/
def retained {I W : Type} [Fintype W] (c : W → Option I) (S : Finset W) (L : Finset I) :=
  (cell c none \ S) ∪ L.biUnion fun i => cell c (some i) \ S

omit [Fintype I] in
theorem mem_retained {L : Finset I} : x ∈ retained c S L ↔
    x ∉ S ∧ (c x = none ∨ ∃ i ∈ L, c x = some i) := by
  simp only [retained,Finset.mem_union,Finset.mem_sdiff,Finset.mem_biUnion,mem_cell]
  grind

omit [Fintype I] in
theorem retained_insert (c : W → Option I) (S : Finset W) (L : Finset I) (i) :
    retained c S (insert i L) = retained c S L ∪ (cell c (some i) \ S) := by
  rw [retained,retained,Finset.biUnion_insert,Finset.union_comm (cell c (some i) \ S),
    Finset.union_assoc]

theorem retained_all (c : W → Option I) (S : Finset W) :
    retained c S Finset.univ = Finset.univ \ S := by
  ext x
  cases h : c x <;> simp [mem_retained,h]

include P F V

theorem Profile.add_cells (hf : Factor G (cell c none \ (U ∪ D)) t (N-k)) (L : Finset I) :
    Factor G (retained c (U ∪ D) L) (t+L.card) (N-k) := by
  obtain ⟨_,hleft,counts⟩ := P.remainder_size F V
  induction L using Finset.induction_on with
  | empty => simpa [retained] using hf
  | @insert i L hi ih =>
    have hother (x) (hx : x ∈ retained c (U ∪ D) L) : c x ≠ some i := by
      intro he
      rcases (mem_retained.mp hx).2 with e|⟨j,hj,e⟩
      · simp [he] at e
      exact hi ((Option.some.inj (e.symm.trans he)) ▸ hj)
    have hcard : (cell c (some i) \ (U ∪ D)).card = N-k := by
      simpa only [quota,mul_one] using counts (some i)
    rw [retained_insert,Finset.card_insert_of_notMem hi,← add_assoc]
    apply ih.extend (h := 5*h) hcard
    · rw [hcard]
      have hs := P.scale.below
      rw [mul_assoc] at hs
      have hh := Nat.le_mul_of_pos_left h (show 0 < d+1 by omega)
      have hl := Finset.card_le_univ (insert i L)
      rw [Finset.card_insert_of_notMem hi] at hl
      have := P.total
      rw [← mul_assoc,mul_comm _ 5,mul_assoc]
      have := Nat.mul_le_mul_right h (show t + L.card + 1 ≤ d+1 by omega)
      omega
    · exact Finset.disjoint_left.mpr fun x hx hx' =>
        hother x hx (mem_cell.mp (Finset.mem_sdiff.mp hx').1)
    · intro x hx
      apply (miss_mono G x Finset.sdiff_subset).trans
      apply P.other_miss (hother x hx)
      by_cases h : c x = none
      · exact Or.inr (V.clean x (Finset.mem_sdiff.mpr ⟨mem_cell.mpr h,(mem_retained.mp hx).1⟩))
      exact Or.inl h
    · exact fun x hx => P.cross x i (mem_cell.mp (Finset.mem_sdiff.mp hx).1) _ hother

theorem Profile.restore_factor (hf : Factor G (cell c none \ (U ∪ D)) t (N-k)) :
    Factor G (Finset.univ \ D) (d+1) N := by
  have hfull := P.add_cells F V hf Finset.univ
  rw [retained_all,Finset.card_univ,add_comm t,P.total] at hfull
  have hk := (P.remainder_size F V).1
  have ht : Tiled G (d+1) (N-k) (Finset.univ \ (U ∪ D)) := by
    refine ⟨?_,hfull⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint V.away,Finset.card_univ,V.tiles.size,Nat.sub_mul]
    have hh : D.card = ∑ i, f i := by
      have h₁ := (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (U ∪ D)))
      rw [Finset.card_union_of_disjoint V.away,Finset.card_univ,V.tiles.size] at h₁
      have he := F.order
      have hc := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => V.count i
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,quota_sum,P.total] at hc
      have hw : ∑ i, (cell c i \ (U ∪ D)).card = (Finset.univ \ (U ∪ D)).card := by
        rw [← load_sum c]
        apply Finset.sum_congr rfl
        intro i _
        rw [load_eq]
        congr 1
        ext
        simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_inter]
        tauto
      rw [hw] at hc
      rw [mul_comm (d+1) N] at he
      omega
    rw [hh,← F.order,mul_comm (d+1) N]
    omega
  have hdis : Disjoint U (Finset.univ \ (U ∪ D)) := Finset.disjoint_left.mpr fun _ hx h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hx)
  have heq : U ∪ (Finset.univ \ (U ∪ D)) = Finset.univ \ D := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_union]
    have : x ∈ U → x ∈ D → False := fun hx => Finset.disjoint_left.mp V.away hx
    tauto
  have he := (V.tiles.join ht hdis).factor
  rwa [heq,Nat.add_sub_of_le hk] at he

end Papers.Paper01.KimLiu
