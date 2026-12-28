module

public import Papers.Shared.GraphTheory.CandidateCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

variable {V W I : Type} {X Y F : Finset V} {B S T A : Finset W}
  {x y z : V} {v : W} {C D : V → Finset W} {d c : ℕ} {ζ ε p u τ ρ a : ℝ}

variable {G : SimpleGraph W} [DecidableRel G.Adj] {b : ℝ}

variable {H : SimpleGraph V} [DecidableRel H.Adj] {U R : Finset V}

variable {γ η : ℝ} {t : ℕ}

/-- Minimum fraction after t previously embedded neighbors. The extra
    power allows an initial list restriction. -/
def width (p : ℝ) (t : ℕ) := (p/2)^(t+1)

theorem width_pos (hp : 0 < p) (t : ℕ) : 0 < width p t :=
  pow_pos (by positivity) _

theorem width_le (hp : 0 < p) (hp' : p ≤ 1) (t : ℕ) : width p t ≤ 1 :=
  pow_le_one₀ (by positivity) (by linarith)

theorem width_mono (hp : 0 < p) (hp' : p ≤ 1) (ht : t ≤ d) :
    width p d ≤ width p t :=
  pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.succ_le_succ ht)

/-- τ is a lower bound on the fraction of still available candidates.
    ζ controls losses from one update, ε the regularity parameter. -/
structure EmbeddingScale (d c : ℕ) (p γ ρ τ ζ ε : ℝ) : Prop where
  size : 0 < c
  dense : 0 < p
  upper : p ≤ 1
  fraction : 0 < ρ
  small : ρ ≤ 1
  free : 0 < τ
  quota : 8*τ ≤ ρ*width p d
  initial : γ ≤ width p d/2
  level : 0 < ζ
  change : 2*ζ ≤ p*width p d
  visits : (d:ℝ) ≤ ζ*c
  variance : 40*d*ζ < (ρ*τ)^2
  regular : 0 < ε
  pick : 24*d*ε ≤ τ*ζ

theorem embedding_scale (d : ℕ) (hp : 0 < p) (hp' : p ≤ 1)
    (hγ : γ ≤ width p d/2) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ τ ζ ε C, ∀ c ≥ C, EmbeddingScale d c p γ ρ τ ζ ε := by
  let u := width p d
  have hu : 0 < u := width_pos hp _
  let τ := ρ*u/8
  have hτ : 0 < τ := by unfold τ;positivity
  let ζ := min (p*u/2) ((ρ*τ)^2/(40*d+1))
  have hζ : 0 < ζ := by unfold ζ;positivity
  let ε := τ*ζ/(24*d+1)
  obtain ⟨C,hC⟩ := exists_nat_ge ((d:ℝ)/ζ)
  refine ⟨τ,ζ,ε,C+1,fun c hc => ⟨by omega,hp,hp',hρ,hρ',hτ,?_,hγ,hζ,?_,?_,?_,
    by unfold ε;positivity,?_⟩⟩
  · exact le_of_eq (by unfold τ u;ring)
  · change 2*ζ ≤ p*u
    linarith only [show ζ ≤ p*u/2 from min_le_left _ _]
  · rw [mul_comm ζ,← div_le_iff₀ hζ]
    exact hC.trans (Nat.cast_le.mpr (by omega))
  · have hh := (le_div_iff₀ (show 0 < (40:ℝ)*d+1 by positivity)).mp
      (show ζ ≤ (ρ*τ)^2/(40*d+1) from min_le_right _ _)
    linarith only [hζ,hh]
  unfold ε
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_pos hτ hζ]

theorem EmbeddingScale.next (b : EmbeddingScale d c p γ ρ τ ζ ε)
    (ht : t ≤ d) (ha : p ≤ a) (hh : width p t*c ≤ ((C y).card:ℝ))
    (he : fee G a c F C y v ≤ ζ*(c:ℝ)^2) :
    width p (t+1)*c ≤ ((narrow G v (C y)).card:ℝ) := by
  apply le_trans _ (narrow_lower b.size he)
  have h₁ := mul_le_mul_of_nonneg_left (width_mono b.dense b.upper ht) b.dense.le
  have h₂ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) (C y).card)
  have h₃ := mul_le_mul_of_nonneg_left hh b.dense.le
  have hw : width p (t+1) = width p t * (p/2) := pow_succ _ _
  rw [hw]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right (b.change.trans h₁) (Nat.cast_nonneg (α:=ℝ) c)]

theorem EmbeddingScale.available [Fintype V] (b : EmbeddingScale d c p γ ρ τ ζ ε)
    (hd : H.maxDegree ≤ d) (h : Charged H R F B C c ζ)
    (hf : (F.card:ℝ) ≤ 2*c) (hb : (B.card:ℝ) ≤ 2*c)
    (ha : A ⊆ B) (ha' : ρ*c/2 ≤ (A.card:ℝ))
    (hx : X ⊆ F) (hn : ρ*c ≤ (X.card:ℝ))
    (hl : ∀ x ∈ X, C x ⊆ B ∧ width p (hitsIn H x R)*c ≤ ((C x).card:ℝ)) :
    ∃ x ∈ X, τ*c ≤ ((C x ∩ A).card:ℝ) := by
  refine available_row b.size b.fraction (width_pos b.dense _) b.free b.quota hb
    ha ha' hx hn (fun x hx => ⟨(hl x hx).1,?_⟩)
    (h.bound hd hf b.size b.level b.variance)
  exact le_trans (mul_le_mul_of_nonneg_right
    (width_mono b.dense b.upper (touched_small hd R x : hitsIn H x R ≤ d))
    (Nat.cast_nonneg _)) (hl x hx).2

end Papers.Shared.Regular
