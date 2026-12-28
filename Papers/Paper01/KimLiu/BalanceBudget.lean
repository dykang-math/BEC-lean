module

public import Papers.Paper01.KimLiu.SeedGluing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V} [DecidableRel H.Adj]
  {R : SimpleGraph I} {X S A P Y U T D : Finset V} {i : I} {x y z u v : V}
  {d m k r h t n : ℕ} {δ e : ℝ} {key : V → V} {f : V → I}

variable {σ τ : V → I}

variable [Nonempty I] {s p a l : ℕ}

/-- Bounds expressed before the centers and their pairs are chosen. -/
structure BalanceBudget (n k d r s p : ℕ) (e δ : ℝ) : Prop where
  quota : Allowance n k d r n p (s*d) (s*(d+1)^2) e δ
  mass : 2*(s*(d+1)+p*2) ≤ n
  room : k*(drift k d r:ℝ) + e < (n:ℝ)/(4*k)

theorem BalanceBudget.restrict (w : BalanceBudget n k d r s p e δ) (hδ : 0 ≤ δ)
    (ht : t ≤ n) (ha : a ≤ s*d) (hl : l ≤ s*(d+1)^2) :
    Allowance n k d r t p a l e δ := by
  refine ⟨w.quota.error,w.quota.variance,?_⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ht
  linarith only [w.quota.margin,Nat.cast_le (α:=ℝ) |>.mpr ha,
    Nat.cast_le (α:=ℝ) |>.mpr hl,mul_le_mul_of_nonneg_right hh hδ,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ d/((r:ℝ)+1) by positivity)]

theorem BalanceBudget.per_color (w : BalanceBudget n k d r s p e δ) (hk : 0 < k)
    (hu : n ≤ 2*t) {z : ℝ} (hz : z ≤ (n:ℝ)/(4*k)) :
    k*(drift k d r:ℝ) + z + e < (t:ℝ)/k := by
  have ht : (n:ℝ) ≤ 2*t := by exact_mod_cast hu
  have hl : (n:ℝ)/(4*k)+(n:ℝ)/(4*k) ≤ (t:ℝ)/k := by
    field_simp
    linarith
  linarith only [hl,hz,w.room]

theorem SeedPartition.mass (s' : SeedPartition H S A P Y X key d)
    (hd : H.maxDegree ≤ d)
    (w : BalanceBudget (Fintype.card V) k d r S.card P.card e δ) :
    Fintype.card V ≤ 2*X.card := by
  have hh := s'.order
  have h₁ : A.card ≤ S.card*d := s'.frontier ▸ anchors_size hd S
  have h₂ := w.mass
  rw [mul_add S.card,mul_one] at h₂
  have := s'.size
  omega

theorem SeedPartition.balance (s' : SeedPartition H S A P Y X key d)
    (hd : H.maxDegree ≤ d) (c : ClusterRange d (Fintype.card I) m δ)
    (hm : ∀ i T, miss R i T ≤ m) (hf : HomOn H R A f)
    (ha : ∀ i, (population A f {i}:ℝ) ≤ (Fintype.card V:ℝ)/(4*Fintype.card I))
    (w : BalanceBudget (Fintype.card V) (Fintype.card I) d r S.card P.card e δ) :
    ∃ b, HomOn H R (Finset.univ \ S) b ∧ (∀ x ∈ A, b x = f x) ∧
      ∀ i, (population (Finset.univ \ S) b {i}:ℝ) ≤
        ((Fintype.card V - S.card:ℕ):ℝ)/Fintype.card I + drift (Fintype.card I) d r := by
  have hh : A.card ≤ S.card*d := by rw [s'.frontier];exact anchors_size hd S
  obtain ⟨σ,g,hl,hg,hb⟩ := seed_balance c hd (s'.tests hd hm f)
    (fun y hy => reach_step (s'.near hy))
    (fun _ _ _ _ => s'.locality R f) hm (fun _ _ ht x _ => s'.large hd hm ht x)
    s'.order (w.restrict c.rate.le (Finset.card_le_univ _) hh (reach_card hd S 2))
    (fun i => w.per_color Fintype.card_pos (s'.mass hd w) (ha i))
  obtain ⟨b,h,hf',hp⟩ := s'.glue hf hg hl
  exact ⟨b,h,hf',fun i => (hp i).le.trans (hb i)⟩

end Papers.Paper01.KimLiu
