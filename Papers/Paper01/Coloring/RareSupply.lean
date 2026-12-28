module

public import Papers.Paper01.Coloring.ExtendRare
import Mathlib.Tactic.Linarith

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


theorem Rare.supply (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Room s γ L β)
    (hd : Rare s G Γ n T B F C) (hf : F ⊆ (popular L n)ᶜ) (i : I) :
    0 < (candidates s G Γ B F C i).card ∧
      ((n i:ℝ)-2)*((1+β)*Fintype.card I)+(1-γ/4)*Fintype.card I ≤
        (candidates s G Γ B F C i).card := by
  have hu : ((F.biUnion C).card:ℝ) ≤ 2*(Fintype.card I/L^7)*topSize n := by
    apply (cover_size C (T := F) (l := (topSize n:ℝ)) (fun x hx => Finset.mem_biUnion.mp hx)
      (fun j hj => by rw [hd.card _ hj]; exact Nat.cast_le.mpr (size_le_top ..))).trans
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_le_card hf)).trans (hc.popular_many hs.toReady))
      (Nat.cast_nonneg _)
  have hv : ((marked Γ F (fun j => overfull s G (C j)) i).card:ℝ) ≤
      2*s^2*((s^8)⁻¹*Fintype.card I) := by
    apply (cover_size (fun j => overfull s G (C j)) (T := Γ.neighborFinset i ∩ F)
      (l := (s^8)⁻¹*Fintype.card I) (fun _ h => Finset.mem_biUnion.mp h)
      (fun j hj => (hd.good j (Finset.mem_inter.mp hj).2).few)).trans
    have ht := (hc.divided.bounds hs.toSmallScale hc.nonempty hc.mean).2 i
    have hh : (Γ.neighborFinset i ∩ F).card ≤ Γ.degree i :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (Γ.card_neighborFinset_eq_degree _)
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hh).trans ht) (by positivity)
  have ht := hc.few.lower (by have := hc.two; omega)
  rw [hc.total] at ht
  obtain ⟨hp,ha⟩ := hs.candidates (Nat.cast_pos.mpr hc.colors)
    (Nat.ofNat_le_cast.mpr hc.two) (hc.max_size hs.toReady) ht hc.mean
    (Nat.cast_le.mpr (size_le_top n i))
    (a := ((candidates s G Γ B F C i).card:ℝ)) (by
      apply le_trans _ (add_le_add le_rfl (union_size (union_size hu (h.atColor i)) hv))
      rw [candidates,← Nat.cast_add,add_comm,Finset.card_add_card_compl])
  exact ⟨Nat.cast_pos.mp hp,ha⟩

theorem Rare.draw (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Room s γ L β)
    (hd : Rare s G Γ n T B F C) (hf : F ⊆ (popular L n)ᶜ) (i : I) :
    ∃ p : Law (Fin (n i) → V), Valid G (candidates s G Γ B F C i)
      (fun j => 4/((j:ℝ)*Fintype.card I)) p := by
  have hk : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr hc.colors
  have hω := clique_bound hk hs.small
    (show 64 ≤ γ*Fintype.card I by linarith only [hs.slack_at (hs.slow2.trans h.colors)])
    h.triangles
  obtain ⟨hp,ha⟩ := Rare.supply h hc hs hd hf i
  exact greedy_valid hk (le_mul_of_one_le_left hk.le (le_add_of_nonneg_right hs.betaPos.le))
    (by linarith only [hk,mul_le_of_le_one_left hk.le hs.small]) hω
    (fun x _ => by rw [card_zone,Nat.cast_add,Nat.cast_one]; exact h.closed x) hp ha

theorem Problem.light (h : Problem s γ β G Γ n T B) (hs : Ready s L β)
    (A W : Finset V) :
    Light (watch G (Function.Embedding.refl V) T A) W (Fintype.card I) := by
  constructor
  · intro Z hz
    obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hz
    apply (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
    rw [Finset.card_map]
    linarith only [h.tests _ hx,Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  intro x
  apply (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
  rw [watch,Finset.card_map,G.card_neighborFinset_eq_degree]
  linarith only [h.closed x,mul_le_mul_of_nonneg_right hs.beta
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I)),Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

end Papers.Paper01.Coloring
