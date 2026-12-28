module

public import Papers.Paper01.Parts.SelectPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.GraphCounts
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ} {f : Frame G ε} {Z : Finset V} {z x : V}

/-- Minimal quota in Section 8. -/
structure Surplus (f : Frame G ε) (γ a : ℝ) : Prop extends Candidates f γ a where
  exact_count : ∀ z ∈ f.Z, (f.M z).card = (cluster G ε z).card - D G

theorem Decomposition.surplus (g : Decomposition G ε γ Z) (s : Scale ε γ)
    (ha : 4*γ/ε ≤ a) (ha' : a ≤ ε^60) : ∃ f : Frame G ε, f.Z = Z ∧ Surplus f γ a := by
  have hc (z) (hz : z ∈ Z) :
      (((cluster G ε z).card - D G : ℕ) : ℝ) ≤ a*width G := by
    have hh := (g.parts z hz).size.trans ((s.four (g.centers.low hz)).trans
      (mul_le_mul_of_nonneg_right ha (width_pos G).le))
    apply le_trans _ hh
    rcases le_total (D G) (cluster G ε z).card with hn|hn
    · rw [Nat.cast_sub hn]
      exact le_abs_self _
    rw [Nat.sub_eq_zero_of_le hn,Nat.cast_zero]
    exact abs_nonneg _
  obtain ⟨f,hf,hp,hm⟩ := select_pairs s g _ (fun z _ => quota_surplus G (cluster G ε z)) ha ha' hc
  exact ⟨f,hf,hp,hm⟩

def Frame.shortfall (f : Frame G ε) (i : ↥f.Z) :=
  D G + (f.M i.val).card - (cluster G ε i.val).card

def Frame.fits (f : Frame G ε) :=
  ∀ i : ↥f.Z, (cluster G ε i.val).card ≤ D G + (f.M i.val).card

theorem FullQuota.fits (h : FullQuota f γ a) : f.fits := by
  intro i
  rw [h.exact_count _ i.property]
  have := quota_surplus G (cluster G ε i.val)
  omega

theorem Surplus.fits (h : Surplus f γ a) : f.fits := by
  intro i
  rw [h.exact_count _ i.property]
  omega

theorem Frame.fits.eq (h : f.fits) (i) :
    f.shortfall i + (cluster G ε i.val).card = D G + (f.M i.val).card :=
  Nat.sub_add_cancel (h i)

theorem Frame.fits.real (h : f.fits) (i) :
    (f.shortfall i : ℝ) = width G + (f.M i.val).card - (cluster G ε i.val).card := by
  rw [shortfall,Nat.cast_sub (h i),Nat.cast_add,width]

theorem Candidates.shortfall_le (h : Candidates f γ a) (hf : f.fits) (i) :
    (f.shortfall i : ℝ) ≤ 2*a*width G := by
  rw [hf.real]
  linarith only [h.count _ i.property,(abs_le.mp (h.size _ i.property)).1]

theorem FullQuota.credit (h : FullQuota f γ a) (i : ↥f.Z) :
    ((f.M i.val).card:ℝ) + boundary G (cluster G ε i.val) / width G ≤
      2 * (f.shortfall i : ℝ) := by
  rw [h.fits.real i,h.exact_count _ i.property,quota]
  linarith only [Nat.le_ceil (2*((cluster G ε i.val).card - width G) +
    boundary G (cluster G ε i.val) / width G)]

theorem FullQuota.heavy (h : FullQuota f γ a) (s : Scale ε γ) (i : ↥f.Z) :
    ((f.heavyAt i.val).card:ℝ) ≤ 2*rate ε*(f.shortfall i:ℝ) := by
  have hr := s.rate_ge
  apply (h.heavy_count s i.property).trans
  have hh := mul_le_mul_of_nonneg_left (h.credit i) (zero_le_one.trans hr)
  have hm := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (f.M i.val).card) hr
  rw [show boundary G (cluster G ε i.val) / (ε^15*width G) =
    rate ε*(boundary G (cluster G ε i.val)/width G) by
      rw [rate,div_eq_mul_inv,mul_inv,div_eq_mul_inv]; ring]
  linarith only [hm,hh]

end Papers.Paper01.Parts
