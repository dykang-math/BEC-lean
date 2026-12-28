module

public import Papers.Paper01.KimLiu.WeightEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

variable {W : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

/-- Quantitative comparison of adjacent weight levels. -/
theorem level_gap (k R m : ℕ)
    (hu : (m:ℝ)*M ≤ m*a + (k+1:ℝ)*m*b + D)
    (hl : 2*((m:ℝ)*a-R*D) + (k:ℝ)*(m*b-2*((1+C)*D)) ≤ m*M) :
    (m:ℝ)*(a-b) ≤ (1+2*R+2*k*(1+C))*D := by
  linarith only [hu,hl]

theorem band_loss (hm : 0 < m) (hz : m ≤ R*z)
    (hn : S.card+e = (k+2)*m) (he : 2*e ≤ m) (hr : Robust G m z S)
    (hd : ∀ x ∈ S, miss G x S ≤ m) (hcap : CliqueCap G S (k+2) w M)
    (hs : A ∪ B = S) (hdis : Disjoint A B) (ha : A.card = m)
    (hw : ∀ x ∈ S, w x ≤ a) (hb : 0 ≤ b) (hb' : b ≤ a)
    (hc : ∀ x ∈ B, w x ≤ b)
    (ih₁ : 0 ≤ m*(M-a) - ∑ x ∈ B, w x)
    (ih₂ : ∑ x ∈ B, max (b-w x) 0 ≤ lossFactor R k * (m*(M-a) - ∑ x ∈ B, w x)) :
    0 ≤ (m:ℝ)*M - ∑ x ∈ S, w x ∧
      ∑ x ∈ S, max (a-w x) 0 ≤ lossFactor R (k+1) * (m*M - ∑ x ∈ S, w x) := by
  let D := (m:ℝ)*M - ∑ x ∈ S, w x
  let C := lossFactor R k
  have cp : 0 ≤ C := (lossFactor_pos _ _).le
  have hA : A ⊆ S := hs ▸ Finset.subset_union_left
  have hB : B ⊆ S := hs ▸ Finset.subset_union_right
  have hadd (f : W → ℝ) : ∑ x ∈ S, f x = ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
    rw [← hs,Finset.sum_union hdis]
  have hJ : ∑ x ∈ A, max (a-w x) 0 = m*a - ∑ x ∈ A, w x := by
    rw [Finset.sum_congr rfl (fun x hx => max_eq_left (sub_nonneg.mpr (hw x (hA hx)))),
      Finset.sum_sub_distrib,Finset.sum_const,ha,nsmul_eq_mul]
  have h₀ : 0 ≤ m*a - ∑ x ∈ A, w x := by
    rw [← hJ]
    exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hD : D = (m*a - ∑ x ∈ A, w x) + (m*(M-a) - ∑ x ∈ B, w x) := by
    unfold D
    rw [hadd]
    ring
  have dp : 0 ≤ D := by rw [hD]; exact add_nonneg h₀ ih₁
  have ha' : ∑ x ∈ A, max (a-w x) 0 ≤ D := by rw [hJ]; linarith only [hD,ih₁]
  have hbB : ∑ x ∈ B, max (b-w x) 0 ≤ C*D := ih₂.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hD,h₀]) cp)
  have ht : ∑ x ∈ S, max (b-w x) 0 ≤ (1+C)*D := by
    rw [hadd,add_mul,one_mul]
    exact add_le_add ((Finset.sum_le_sum fun x _ =>
      max_le_max (sub_le_sub hb' (le_refl (w x))) le_rfl).trans ha') hbB
  obtain ⟨U,hu,hcl,hwt⟩ := weight_edge hm hz ha
    (hr.inherit hA le_rfl le_rfl) ha'
  have hl := weight_completion hm hn he hd hcap (hu.trans hA) hcl ht
  have hsz : (B.card:ℝ) ≤ (k+1:ℝ)*m := by
    have he := Finset.card_union_of_disjoint hdis
    rw [hs,ha] at he
    rw [add_mul] at hn
    exact_mod_cast (show B.card ≤ (k+1)*m by rw [add_mul,one_mul]; omega)
  have hsum : ∑ x ∈ B, w x ≤ (k+1:ℝ)*m*b := by
    have h := Finset.sum_le_sum hc
    rw [Finset.sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hsz hb)
  have hup : (m:ℝ)*M ≤ m*a + (k+1:ℝ)*m*b + D := by
    linarith only [hsum,hD,h₀]
  have gap := level_gap (a := a) (b := b) (C := C) k R m hup
    ((add_le_add_left hwt _).trans hl)
  refine ⟨dp,?_⟩
  have htail : ∑ x ∈ B, max (a-w x) 0 ≤ C*D + (k+1:ℝ)*((1+2*R+2*k*(1+C))*D) := by
    calc
      _ ≤ ∑ x ∈ B, (max (b-w x) 0 + (a-b)) := Finset.sum_le_sum fun x _ =>
        max_le (by linarith only [le_max_left (b-w x) 0])
          (add_nonneg (le_max_right _ _) (sub_nonneg.mpr hb'))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        apply add_le_add hbB
        exact (mul_le_mul_of_nonneg_right hsz (sub_nonneg.mpr hb')).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left gap (by positivity))
  rw [hadd]
  apply (add_le_add ha' htail).trans
  rw [lossFactor]
  change _ ≤ (1 + C + (k+1:ℝ)*(1+2*R+2*k*(1+C))) * D
  exact le_of_eq (by ring)

end Papers.Paper01.KimLiu
