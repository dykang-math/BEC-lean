module

public import Papers.Paper01.Both.Absorption
public import Papers.Paper01.RoundingProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


/-- Real class sizes with a common value off a controlled exceptional set. -/
structure Planned (n : ℕ) (β : ℝ) (f : Frame G ε) (g : Frame F ε)
    (E : Finset ↥f.Z) (l : ℝ) (v : ↥f.Z → ℝ) : Prop where
  few : (E.card:ℝ) + 1 ≤ β * Fintype.card ↥f.Z
  level : Fintype.card ↥f.Z * l ≤ 2 * Fintype.card g.Node
  common : ∀ i ∉ E, v i = l
  range : ∀ i, 0 ≤ v i ∧ v i ≤ l
  reduce : ∀ i, baseSize n f g - f.shortfall i ≤ v i
  active : ∀ i, 0 < v i → Active β f g i
  total : ∑ i, v i = Fintype.card g.Node

theorem Board.complement_size (h : Board k n ε β f g) {E : Finset ↥f.Z}
    (he : (E.card:ℝ)+1 ≤ β * Fintype.card ↥f.Z) :
    (Fintype.card ↥f.Z:ℝ) ≤ 2 * (Eᶜ.card:ℝ) := by
  have hx := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_add_card_compl E)
  rw [Nat.cast_add] at hx
  linarith only [he,hx,h.count_pos,mul_le_mul_of_nonneg_right h.range.tiny h.count_pos.le]

theorem Board.common_level (h : Board k n ε β f g) {E : Finset ↥f.Z}
    (he : (E.card:ℝ)+1 ≤ β * Fintype.card ↥f.Z)
    (hs : Fintype.card ↥f.Z * baseSize n f g - Fintype.card g.Node ≤
      ∑ i ∈ E, reduction n f g i) :
    ∃ l : ℝ, baseSize n f g ≤ l ∧ Fintype.card ↥f.Z * l ≤ 2 * Fintype.card g.Node ∧
      (∑ i ∈ E, (baseSize n f g - reduction n f g i)) + Eᶜ.card*l = Fintype.card g.Node := by
  let z := baseSize n f g
  let b := ∑ i ∈ E, (z - reduction n f g i)
  have hp : 0 ≤ b :=
    Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (min_le_left _ _))
  have hb : b + Eᶜ.card * z ≤ Fintype.card g.Node := by
    have hx := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_add_card_compl E)
    rw [Nat.cast_add] at hx
    dsimp [b,z]
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    linarith only [hs,congrArg (fun x => x * baseSize n f g) hx]
  have ha := h.complement_size he
  have hc : 0 < (Eᶜ.card:ℝ) := by linarith only [ha,h.count_pos]
  let l := ((Fintype.card g.Node:ℝ) - b) / Eᶜ.card
  have hl : z ≤ l := (le_div_iff₀ hc).mpr (by linarith only [hb])
  have hm : b + Eᶜ.card * l = Fintype.card g.Node := by
    rw [show (Eᶜ.card:ℝ)*l = _ from mul_div_cancel₀ _ hc.ne']
    exact add_sub_cancel _ _
  exact ⟨l,hl,by linarith only [hp,hm,mul_le_mul_of_nonneg_right ha (h.base_nonneg.trans hl)],hm⟩

theorem Board.plan (h : Board k n ε β f g) : ∃ E l v, Planned n β f g E l v := by
  obtain ⟨E,hx,he,hs⟩ := h.absorb
  obtain ⟨l,hl,ha,ht⟩ := h.common_level he hs
  let v := fun i => if i ∈ E then baseSize n f g - reduction n f g i else l
  have hc : ∀ i ∉ E, v i = l := fun i hi => ite_eq_right hi
  refine ⟨E,l,v,he,ha,hc,?_,?_,?_,?_⟩
  · intro i
    dsimp [v]
    split
    · exact ⟨sub_nonneg.mpr (min_le_left _ _), (sub_le_self _ (h.reduction_nonneg i)).trans hl⟩
    exact ⟨h.base_nonneg.trans hl,le_rfl⟩
  · intro i
    dsimp [v]
    split
    · exact sub_le_sub_left (min_le_right _ _) _
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans hl
  · intro i hi
    by_contra hu
    have hh : i ∈ E := hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
    simp [v,hh,reduction,min_eq_left (h.excluded_gap i hu)] at hi
  rw [← Finset.sum_add_sum_compl E]
  have hx' := Finset.sum_congr (s₁ := Eᶜ) rfl (fun i hi => hc i (Finset.mem_compl.mp hi))
  rw [hx',Finset.sum_const,nsmul_eq_mul,← ht]
  exact congrArg (· + (Eᶜ.card:ℝ)*l) (Finset.sum_congr rfl (fun i hi => ite_eq_left hi))

open Tables

theorem Board.margin_bounds (h : Board k n ε β f g)
    {E : Finset ↥f.Z} {l : ℝ} {v : ↥f.Z → ℝ} (p : Planned n β f g E l v) (i : ↥f.Z) :
    0 ≤ margin (D G) f.shortfall v i ∧
    margin (D G) f.shortfall v i ≤ width G * (↑(n - Fintype.card f.Node - Fintype.card g.Node):ℝ)
      / ((n:ℝ)-Fintype.card f.Node) := by
  change 0 ≤ width G - (f.shortfall i : ℝ) - v i ∧
    width G - (f.shortfall i:ℝ) - v i ≤ _
  constructor
  · linarith only [h.size_small p.level,h.gap_small i,(p.range i).2,width_pos G]
  have ht := h.remaining
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),le_div_iff₀ h.den_pos]
  linarith only [h.base_eq,mul_le_mul_of_nonneg_right (p.reduce i) h.den_pos.le]

end Papers.Paper01.Both
