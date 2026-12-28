module

public import Papers.Paper01.KimLiu.Flexible
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- A finite-order instance for a prescribed range of flexible vertices. -/
def Embeds (d n : ℕ) (test : ℕ → Prop) : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
      H.maxDegree ≤ d → Dense d n G → test (flex d H).card → Contains G H

/-- Only the exact host degree bound and the ordinary maximum degree are needed. -/
def Few (d : ℕ) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    Embeds d n (fun f => (f : ℝ) ≤ μ * n)

def Many (d : ℕ) : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    Embeds d n (fun f => μ * n ≤ (f : ℝ))

/-- This is the target for one fixed degree, with the threshold uniform in the graphs. -/
def Fixed (d : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, Embeds d n (fun _ => True)

variable {V W : Type} [Fintype V] [Fintype W]
  {H : SimpleGraph V} {G : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel G.Adj]
  {d n : ℕ}

theorem fixed_of_cases (h₁ : Few d) (h₂ : Many d) : Fixed d := by
  obtain ⟨μ,hμ,hμ',a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂ μ hμ hμ'
  refine ⟨max a b,?_⟩
  intro n hn V W _ _ hv hw H G _ _ hd hg _
  rcases le_total ((flex d H).card : ℝ) (μ*n) with h | h
  · exact ha n ((le_max_left _ _).trans hn) V W hv hw H G hd hg h
  · exact hb n ((le_max_right _ _).trans hn) V W hv hw H G hd hg h

theorem degree_one (hv : Fintype.card V = n) (hw : Fintype.card W = n)
    (hd : H.maxDegree ≤ 1) (h : (H.maxDegree+1)*(G.maxDegree+1) ≤ n+1) : Packs H G := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · exact packs_of_card_zero (hv.trans hn) (hw.trans hn)
  apply sauer_spencer H G (hv.trans hw.symm)
  rw [hv]
  rcases Nat.eq_zero_or_pos H.maxDegree with h0|h0
  · simpa [h0]
  · rw [show H.maxDegree = 1 by omega] at h ⊢
    omega

theorem bounded_of_fixed {K : ℕ} (h : ∀ t, 2 ≤ t → t ≤ K → Fixed t) :
    ∃ n₀ : ℕ, KimLiuAt K n₀ := by
  have hu : ∃ a : ℕ, ∀ t, 2 ≤ t → t ≤ K → ∀ n ≥ a, Embeds t n (fun _ => True) := by
    induction K with
    | zero => exact ⟨0,fun t ht ht' => by omega⟩
    | succ k ih =>
      obtain ⟨a,ha⟩ := ih (fun t ht htk => h t ht (Nat.le_succ_of_le htk))
      by_cases hk : 2 ≤ k+1
      · obtain ⟨b,hb⟩ := h _ hk le_rfl
        refine ⟨max a b,fun t ht htk n hn => ?_⟩
        rcases htk.eq_or_lt with rfl | hlt
        · exact hb n ((le_max_right _ _).trans hn)
        · exact ha t ht (Nat.le_of_lt_succ hlt) n ((le_max_left _ _).trans hn)
      · exact ⟨0,fun t ht ht' => by omega⟩
  obtain ⟨a,ha⟩ := hu
  have one (n : ℕ) (hn : a ≤ n) (V W : Type) [Fintype V] [Fintype W]
      (hv : Fintype.card V = n) (hw : Fintype.card W = n)
      (H : SimpleGraph V) (F : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj]
      (hk : H.maxDegree ≤ K) (hp : (H.maxDegree+1)*(F.maxDegree+1) ≤ n+1) : Packs H F := by
    by_cases hd : H.maxDegree ≤ 1
    · exact degree_one hv hw hd hp
    apply (contains_compl_iff (hv.trans hw.symm) F).mp
    exact ha _ (by omega : 2 ≤ H.maxDegree) hk n hn V W hv hw H Fᶜ le_rfl
      (dense_compl hw hp) trivial
  refine ⟨a,?_⟩
  intro n hn V W _ _ hv hw H F _ _ hk hp
  rcases min_le_iff.mp hk with hk | hk
  · exact one n hn V W hv hw H F hk hp
  · exact (one n hn W V hw hv F H hk (by rwa [mul_comm])).symm

theorem kimLiu13_of_cases (h₁ : ∀ d, 2 ≤ d → Few d) (h₂ : ∀ d, 2 ≤ d → Many d) :
    KimLiu13 :=
  fun _ => bounded_of_fixed fun d hd _ => fixed_of_cases (h₁ d hd) (h₂ d hd)

end Papers.Paper01.KimLiu
