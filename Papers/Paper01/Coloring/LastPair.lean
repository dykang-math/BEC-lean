module

public import Papers.Paper01.Coloring.PairPalette
public import Papers.Shared.Probability.AvoidInDraw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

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


open Papers.Shared.PermutationStats

variable {S Z : Finset H} {A D a : ℝ}

def readPair (p : H × H) : Fin 2 → H := prepend p.1 (fun _ : Fin 1 => p.2)

omit [Fintype H] in
theorem skips_pair {z : H × H} (hs : z.1 ∉ Z) (ht : z.2 ∉ Z) :
    skips Z (readPair z) := skips_cons hs (fun _ => ht)

theorem gap_draw {b : ℕ → ℝ} (hw : 0 < (gaps P W).card) :
    ∃ p : Law (Fin 2 → H), Valid P W b p ∧
      ∀ Z : Finset H, ((gaps P (W \ Z)).card:ℝ)/(gaps P W).card ≤ p.prob (skips Z) := by
  let f := fun x : ↥(gaps P W) => readPair x.val
  refine ⟨(flat hw).push f,⟨?_,?_⟩,?_⟩
  · intro w hw'
    obtain ⟨⟨⟨x,y⟩,hxy⟩,_,rfl⟩ := Law.push_support hw'
    obtain ⟨hx,hy,hh⟩ := mem_gaps.mp hxy
    obtain ⟨hne,hn⟩ := not_or.mp (mt mem_zone.mpr hh)
    exact clean_pair hx hy (Ne.symm hne) hn
  · intro i hi
    unfold remain at hi
    omega
  intro Z
  rw [Law.push_prob]
  let E := fun z : H × H => skips Z (readPair z)
  rw [show (fun i : ↥(gaps P W) => skips Z (f i)) = fun i => E i.val from rfl,
    flat_prob hw E]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  rintro ⟨x,y⟩ hx
  obtain ⟨hx,hy,h⟩ := mem_gaps.mp hx
  obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
  exact mem_sectionOf.mpr ⟨mem_gaps.mpr ⟨hx,hy,h⟩,skips_pair hx' hy'⟩

theorem gap_ratio (hr : 0 < R) (hk : 0 < (k:ℝ))
    (hw : (W.card:ℝ) ≤ R*k)
    (hf : R⁻¹*(k:ℝ)^2/8 ≤ (gaps P (W \ Z)).card)
    (hp : 0 < (gaps P W).card) :
    1/(8*R^3) ≤ ((gaps P (W \ Z)).card:ℝ)/(gaps P W).card := by
  have hx : ((gaps P W).card:ℝ) ≤ (R*k)^2 := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2)
    have hh := Finset.card_le_card (Finset.filter_subset
      (fun p : H × H => p.2 ∉ zone P p.1) (W ×ˢ W))
    rw [Finset.card_product] at hh
    rw [sq]
    exact_mod_cast hh
  rw [le_div_iff₀ (Nat.cast_pos.mpr hp)]
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  apply le_trans _ hf
  exact le_of_eq (by field_simp)

theorem AfterClique.last_two (h : AfterClique P k R) (hs : SizeData s K k ℓ R)
    (hw : (W.card:ℝ) ≤ R*k) (hl : 2*D+(1-R⁻¹/4)*k ≤ W.card) (hd : 0 ≤ D) :
    ∃ p : Law (Fin 2 → H), Valid P W (fun j => 4/((j:ℝ)*k)) p ∧
      ∀ Z : Finset H, (Z.card:ℝ) ≤ 2*D → 1/(8*R^3) ≤ p.prob (skips Z) := by
  obtain ⟨hk,hb,hu,_⟩ := hs.scale_pairs
  have hr : 0 < R := by linarith [hs.largeR]
  have hp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hh (Z : Finset H) (hZ : (Z.card:ℝ) ≤ 2*D) :
      R⁻¹*(k:ℝ)^2/8 ≤ (gaps P (W \ Z)).card := by
    have hm := Nat.cast_le (α := ℝ) |>.mpr
      (Finset.card_le_card_sdiff_add_card (s := W) (t := Z))
    rw [Nat.cast_add] at hm
    exact many_gaps hp (by linarith) hb
      (fun x _ => by rw [localCount_full]; exact h.tri x)
      (Finset.subset_univ _) (by linarith)
  have hh' := hh ∅ (by simp; linarith)
  rw [Finset.sdiff_empty] at hh'
  have hgap := Nat.cast_pos.mp ((by positivity : 0 < R⁻¹*(k:ℝ)^2/8).trans_le hh')
  obtain ⟨p,hp',ht⟩ := gap_draw (b := fun j => 4/((j:ℝ)*k)) hgap
  exact ⟨p,hp',fun Z hZ => (gap_ratio hr hp hw (hh Z hZ) hgap).trans (ht Z)⟩

end Papers.Paper01.Coloring
