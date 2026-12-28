module

public import Papers.Paper01.KimLiu.FactorExtension

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- Robust clique tiling needed for last parts of size at least three units.
    Nonneighbors include the vertex itself. -/
def InteriorAt (t Z C : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (B : Finset W) (N h z : ℕ), 1 ≤ h → C*h ≤ N → N ≤ Z*z →
    B.card = t*N → (∀ x ∈ B, miss G x B ≤ N+h) →
    Robust G (N+h) z B → Factor G B t N

def Interior : Prop := ∀ t Z : ℕ, 3 ≤ t → 1 ≤ Z → ∃ C, InteriorAt t Z C



variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
  [DecidableRel G.Adj] {x y : W} {U A B S T : Finset W} {c : W → Option I}
  {d n r m p t a h z N k : ℕ}
  {j i : Option I} {f : Option I → ℕ} {J : Type} [Fintype J]

variable {src dst : J → Option I} {E : J → Finset W} {K : Finset J} {D R Z : Finset W}
variable {ℓ : ℕ} {C : J → Finset W} {Q : Finset (Finset W)}

variable (P : Profile G c d t m p a h z) (F : Counts c d t m p N f)
  (V : Remaining G c d t a h N D U k)

variable {Z' C' : ℕ}

theorem interior_finite (hf : Interior) (d : ℕ) (hZ : 1 ≤ Z') :
    ∃ C, ∀ t, 3 ≤ t → t ≤ d+1 → InteriorAt t Z' C := by
  have h (t : ℕ) : ∃ C, 3 ≤ t → InteriorAt t Z' C := by
    by_cases ht : 3 ≤ t
    · obtain ⟨C,hc⟩ := hf t Z' ht hZ
      exact ⟨C,fun _ => hc⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose C hC using h
  let D := Finset.range (d+2)
  refine ⟨∑ t ∈ D, C t,fun t ht hu W _ G _ B N h z hh hm => ?_⟩
  exact hC t ht W G B N h z hh ((Nat.mul_le_mul_right h
    (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _)
      (show t ∈ D from Finset.mem_range.mpr (by omega)))).trans hm)

include P F V

theorem Profile.finish_small (ht : t ≤ 2) : Factor G (Finset.univ \ D) (d+1) N := by
  have hq := (P.remainder_size F V).2.2 none
  apply P.restore_factor F V
  rw [quota,mul_comm] at hq
  rcases (show t = 1 ∨ t = 2 by have := P.last; omega) with rfl|rfl
  · rw [one_mul] at hq
    exact singleton_factor G hq
  exact paired_factor (V.paired rfl) hq

theorem Profile.finish_large (ht : 3 ≤ t) (hf : InteriorAt t Z' C')
    (hn : Fintype.card W ≤ Z'*z)
    (hi : (d+1)*(C'+2)*h ≤ Fintype.card W) :
    Factor G (Finset.univ \ D) (d+1) N := by
  obtain ⟨hk,hm,hc⟩ := P.remainder_size F V
  apply P.restore_factor F V
  have hN : N-k ≤ Fintype.card W := by
    have := Nat.le_mul_of_pos_left N (show 0 < d+1 by omega)
    have := F.order
    omega
  have hsmall : C'*h ≤ N-k := by
    have ho := P.scale.order.2
    rw [mul_assoc] at hi
    have hh := (Nat.mul_lt_mul_left (show 0 < d+1 by omega)).mp
      (hi.trans_lt (lt_trans (Nat.lt_succ_self _) ho))
    rw [add_mul] at hh
    omega
  refine hf W G _ _ h z P.room_sizes.1 hsmall (hN.trans hn) ?_ (fun x _ =>
    (P.missing x _).trans hm) ?_
  · rw [hc,quota,mul_comm]
  exact (P.strong (by omega)).inherit Finset.sdiff_subset le_rfl (by omega)

omit P F V in
theorem deletions_of_interior (hf : Interior) (d : ℕ) : DeletionTheorem d := by
  intro Z hZ
  obtain ⟨C,hC⟩ := interior_finite hf d hZ
  refine ⟨(d+1)*(C+2),?_⟩
  intro W _ I _ G _ c t m p a h z P hn hi N f F
  obtain ⟨R,hR,hr⟩ := P.arrange F
  refine ⟨R,hR,fun D hd he => ?_⟩
  obtain ⟨U,k,V⟩ := hr D hd (funext he)
  by_cases ht : t ≤ 2
  · exact P.finish_small F V ht
  have hl : 3 ≤ t := by omega
  exact P.finish_large F V hl (hC t hl (by have := P.total; omega)) hn hi

omit P F V in
theorem few_of_interior (hf : Interior) (hd : 2 ≤ d) : Few d :=
  few_of_deletions hd (deletions_of_interior hf d)

end Papers.Paper01.KimLiu
