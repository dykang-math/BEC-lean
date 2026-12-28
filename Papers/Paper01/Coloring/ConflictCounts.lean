module

public import Papers.Paper01.Coloring.PopularPeak
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}

/-- The final intersection threshold, after any last vertex is added. -/
def excess (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) :=
  level s < ((X ∩ G.neighborFinset v).card:ℝ)

def overfull (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :=
  Finset.univ.filter (excess s G X)

def heavyAt (s : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (C : I → Finset V) (x : V) :=
  Finset.univ.filter fun i => excess s G (C i) x

omit [Fintype I] in
theorem not_fits {X Y : Finset V} (h : ¬ Fits s G X Y) : ∃ x ∈ Y, excess s G X x := by
  unfold Fits at h
  push Not at h
  exact h

theorem Split.conflict_count {a b : ℝ} (hc : Split n C)
    (ha : ∀ i, ((overfull s G (C i)).card:ℝ) ≤ a)
    (hb : ∀ x, ((heavyAt s G C x).card:ℝ) ≤ b) (i : I) :
    ((row (conflict s G C).Adj i).card:ℝ) ≤ a + n i*b := by
  obtain ⟨p,_,hp⟩ := hc.lift (overfull s G (C i))
  let Y := (C i).biUnion (heavyAt s G C)
  have hy : (Y.card:ℝ) ≤ n i*b := by
    rw [← hc.card]
    exact cover_size (heavyAt s G C) (fun _ h => Finset.mem_biUnion.mp h) (fun x _ => hb x)
  apply le_trans _ (union_size (image_size p (ha i)) hy)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  have hd := (mem_row.mp hj).2
  by_cases he : Fits s G (C i) (C j)
  · obtain ⟨x,hx,hf⟩ := not_fits (fun h' => hd ⟨he,h'⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩)
  obtain ⟨x,hx,hf⟩ := not_fits he
  exact Finset.mem_union_left _ (hp _ ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩)

theorem Ready.room (h : Ready s L β) : 64*L ≤ s := by
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.largeL 6
  norm_num at hl
  have ht := h.slow7
  rw [pow_succ] at ht
  exact (mul_le_mul_of_nonneg_right hl h.pos.le).trans ht

theorem sparse_of_counts (hc : SmallClasses s L β Γ n T) (hs : Ready s L β)
    (h : Split n C)
    (ha : ∀ i, ((overfull s G (C i)).card:ℝ) ≤ (s^8)⁻¹*Fintype.card I)
    (hb : ∀ x, ((heavyAt s G C x).card:ℝ) ≤ 3*((s^8)⁻¹*Fintype.card I)) (i : I) :
    ((row (conflict s G C).Adj i).card:ℝ) ≤ (s^7)⁻¹*Fintype.card I := by
  have hp : 0 < s := by linarith [hs.large]
  have hn : 1+3*(n i:ℝ) ≤ s := by
    linarith only [hs.one,hs.room,hc.max_size hs,(Nat.cast_le (α := ℝ)).mpr (size_le_top n i)]
  apply (h.conflict_count ha hb i).trans
  have he : s*((s^8)⁻¹ * Fintype.card I) = (s^7)⁻¹*Fintype.card I := by
    rw [pow_succ,mul_inv,← mul_assoc,mul_left_comm s, mul_inv_cancel₀ hp.ne',mul_one]
  linarith only [he,mul_le_mul_of_nonneg_right hn
    (show 0 ≤ (s^8)⁻¹ * Fintype.card I by positivity)]

end Papers.Paper01.Coloring
