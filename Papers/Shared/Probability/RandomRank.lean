module

public import Papers.Shared.Probability.LocalVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open PermutationStats

variable {Ω V I U J : Type*} [Fintype Ω] [Fintype V] [Fintype U]
  [Nonempty U] {X S T : Finset V} {x y : V} {A : Finset I} {K : Finset J}
  {a b : ℝ} {m d k : ℕ}

omit [Fintype V] in
theorem count_flags (S : Finset V) (P : V → Prop) [DecidablePred P] :
    ∑ x ∈ S, flag (P x) = ((S.filter P).card : ℝ) := by
  rw [Finset.card_filter,Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [flag,h]

def early {V U : Type*} [LinearOrder U] (S : Finset V) (σ : V → U) (x : V) :=
  (S.filter fun y => σ y < σ x).card

/-- A threshold lower bound on the fraction of acceptable ranks. -/
def RankShare (q m k : ℕ) (a : ℝ) :=
  a ≤ 1 ∧ ∀ j : ℕ, k ≤ j*m → q*a ≤ j

omit [Fintype V] [Fintype U] [Nonempty U] in
theorem RankShare.sum_le [LinearOrder U] (h : RankShare S.card m k a) (σ : V → U) :
    S.card*a ≤ ∑ x ∈ S, flag (early S σ x*m < k) := by
  let B := S.filter fun x => early S σ x*m < k
  have he : (∑ x ∈ S, flag (early S σ x*m < k)) = (B.card:ℝ) := count_flags S _
  rw [he]
  rcases (S \ B).eq_empty_or_nonempty with hz|hn
  · have h' : S ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hz
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h.1).trans (by exact_mod_cast Finset.card_le_card h')
  obtain ⟨x,hx,hm⟩ := Finset.exists_min_image _ σ hn
  obtain ⟨hx,hb⟩ := Finset.mem_sdiff.mp hx
  apply (h.2 (early S σ x) (le_of_not_gt fun he => hb (Finset.mem_filter.mpr ⟨hx,he⟩))).trans
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨hy,hlt⟩ := Finset.mem_filter.mp hy
  exact Classical.byContradiction fun hn => hlt.not_ge (hm y (Finset.mem_sdiff.mpr ⟨hy,hn⟩))

omit [Fintype V] [Fintype U] [Nonempty U] in
theorem early_swap [LinearOrder U] (σ : V → U) (hx : x ∈ S) (hy : y ∈ S) :
    early S ((Equiv.swap x y).arrowCongr (Equiv.refl U) σ) x = early S σ y := by
  have h (z) (hz : z ∈ S) : Equiv.swap x y z ∈ S := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine Finset.card_bij' (fun z _ => Equiv.swap x y z) (fun z _ => Equiv.swap x y z)
    ?_ ?_ (fun z _ => Equiv.swap_apply_self _ _ _) (fun z _ => Equiv.swap_apply_self _ _ _)
  · intro z hz
    obtain ⟨hz,hle⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨h z hz,by simpa [Equiv.arrowCongr_apply] using hle⟩
  intro z hz
  obtain ⟨hz,hle⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨h z hz,by simpa [Equiv.arrowCongr_apply] using hle⟩

theorem RankShare.chance (U : Type*) [Fintype U] [Nonempty U] [LinearOrder U]
    (h : RankShare S.card m k a) (hx : x ∈ S) :
    a ≤ (equip (V → U)).prob (fun σ => early S σ x*m < k) := by
  let p := equip (V → U)
  let g (x : V) (σ : V → U) := flag (early S σ x*m < k)
  have he (y) (hy : y ∈ S) : p.avg (g y) = p.avg (g x) := by
    rw [← equip_perm ((Equiv.swap x y).arrowCongr (Equiv.refl U)) (g x)]
    exact p.avg_congr fun σ _ => by simp [g,early_swap _ hx hy]
  have hh : S.card*a ≤ p.avg (fun σ => ∑ y ∈ S, g y σ) :=
    (p.avg_const _).symm.le.trans (p.avg_mono (fun σ _ => h.sum_le σ))
  rw [p.avg_sum S g,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Finset.card_pos.mpr ⟨x,hx⟩)

end Papers.Shared.Draws
