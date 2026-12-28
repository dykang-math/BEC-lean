module

public import Papers.Paper01.Coloring.RareSupply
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


theorem Rare.step (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Room s γ L β)
    (hd : Rare s G Γ n T B F C) (hf : F ⊆ (popular L n)ᶜ) (hi : i ∉ F)
    (hu : ∀ x, countAt s G F C x ≤ u x)
    (hr : risk s (Fintype.card I) (m+1) u < 1) :
    ∃ C' u', Rare s G Γ n T B (insert i F) C' ∧
      (∀ x, countAt s G (insert i F) C' x ≤ u' x) ∧ risk s (Fintype.card I) m u' < 1 := by
  obtain ⟨p,hp⟩ := Rare.draw h hc hs hd hf i
  have ha : Controlled p id (candidates s G Γ B F C i) (Fintype.card I) :=
    ⟨Nat.cast_pos.mpr hc.colors,fun y hy => (hp.clean y hy).mem,hp.cap⟩
  have hb := hc.budget hs.toSmallScale (hd.protect i) (size_le_top n i)
    G (Function.Embedding.refl V)
  obtain ⟨y,hy,hpass,hnew⟩ := ha.select hb (h.light hs.toReady _ _) hs.large hs.log hr
  obtain ⟨hx,hw,hg,ht,hsub⟩ := class_of_draw (hp.clean y hy) hpass
  exact ⟨_,_,hd.extend hi hx hg hw ht,tally_append hi hsub hu,hnew⟩

theorem Problem.rare_partial (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Room s γ L β)
    (hf : F ⊆ (popular L n)ᶜ) (hm : F.card + m ≤ Fintype.card I) :
    ∃ C u, Rare s G Γ n T B F C ∧
      (∀ x, countAt s G F C x ≤ u x) ∧ risk s (Fintype.card I) m u < 1 := by
  induction F using Finset.induction_on generalizing m with
  | empty =>
    have hn := hc.mean.trans (mul_le_mul_of_nonneg_right
      (show L ≤ s by linarith [hs.slow,hs.pos]) (Nat.cast_nonneg _))
    have ht := risk_start hs.large hs.log hn (t := m) (Nat.cast_le.mpr (by simpa using hm))
    refine ⟨fun _ => ∅,fun _ => 0,⟨⟨?_,?_,?_⟩,?_,?_⟩,?_,ht.trans (by norm_num)⟩ <;>
      simp [countAt]
  | @insert i F hi ih =>
    have hh := (Finset.subset_insert i F).trans hf
    rw [Finset.card_insert_of_notMem hi] at hm
    obtain ⟨C,u,hc',hu,hr⟩ := ih hh (m := m+1) (by omega)
    exact Rare.step h hc hs hc' hh hi hu hr

/-- All rare labels are now fixed at once. In addition to pairwise compatibility
we retain a separate bound for each vertex, independent of the size of K. -/
theorem Problem.rare_colors (h : Problem s γ β G Γ n T B)
    (hc : SmallClasses s L β Γ n T) (hs : Room s γ L β) :
    ∃ C, Rare s G Γ n T B (popular L n)ᶜ C ∧
      ∀ x, (countAt s G (popular L n)ᶜ C x:ℝ) ≤ (s^8)⁻¹*Fintype.card I := by
  obtain ⟨C,u,hc',hu,hr⟩ := h.rare_partial hc hs (Finset.Subset.refl _) (m := 0)
    (by rw [add_zero]; exact Finset.card_le_univ _)
  exact ⟨C,hc',fun x => (Nat.cast_le.mpr (hu x)).trans
    (risk_clear hs.large (Nat.cast_nonneg _) hr x)⟩

end Papers.Paper01.Coloring
