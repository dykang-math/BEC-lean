module

public import Papers.Paper01.KimLiu.InitialRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Regular
variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {R : SimpleGraph I} {U : I → Finset W}
  {X S A D : Finset V} {i : I} {x y z : V}
  {d n m k c a r t M K J Z : ℕ} {δ ε η p e γ : ℝ} {f : V → I}

variable {L : V → Finset W} {B : Finset W} {C : Finset I}

/-- Reduction and balanced cluster assignment for the residual host.
    In particular, t is fixed before ε, η and the cluster-size demand C. -/
theorem allocate_residual (b : BalanceScale d Z J M r δ) (hz : 0 < Z)
    (rate : ReductionRate d δ p) (g : InitialRate d M t p γ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/4)
    (hε : 0 < ε) (hη : 0 < η) (ht : η ≤ p/4) (C : ℕ) :
    ∃ N : ℕ, ∀ (V W : Type) [Fintype V] [Fintype W],
      ∀ (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
        (S : Finset V) (L : V → Finset W),
      N ≤ Fintype.card V → Fintype.card W = Fintype.card V - S.card →
      H.maxDegree ≤ d → Fintype.card V ≤ Z*(flex d H).card →
      t*S.card ≤ Fintype.card V →
      (∀ x B, miss G x B ≤ hostMiss d (Fintype.card V)) →
      Eligible H S L d (Fintype.card V) →
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (U : I → Finset W) (c : ℕ) (f : V → I),
        C ≤ c ∧ Regular.System G U c ε η ∧
        Allocation H G U (Finset.univ \ S) (anchors H S) L f c ε p γ (2*η) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (1/p)
  obtain ⟨K,hK⟩ := local_regularity hε hη m
  obtain ⟨a,ha⟩ := b.allocate hz K
  obtain ⟨c₁,hc₁⟩ := exists_nat_ge (2/γ)
  obtain ⟨c₂,hc₂⟩ := exists_nat_ge ((drift K d r:ℝ)/η)
  obtain ⟨N,hN⟩ := hK (C+c₁+c₂)
  refine ⟨a+t+2*N,?_⟩
  intro V W _ _ H G _ _ S L hn hw hd hf hs hb hl
  have hn₀ : 2*S.card ≤ Fintype.card V := (Nat.mul_le_mul_right _ g.twice).trans hs
  obtain ⟨I,inst,ne,U,c,hk,hk',hc,s⟩ := hN W G (by omega)
  have hk₀ : 1 ≤ p*Fintype.card I := by
    rw [mul_comm,← div_le_iff₀ rate.pos]
    exact hm.trans (Nat.cast_le.mpr hk)
  have hx : 2 ≤ γ*c := by
    rw [mul_comm,← div_le_iff₀ hγ]
    exact hc₁.trans (Nat.cast_le.mpr (by omega))
  have he : (drift K d r:ℝ) ≤ η*c := by
    rw [mul_comm,← div_le_iff₀ hη]
    exact hc₂.trans (Nat.cast_le.mpr (by omega))
  have hcov := s.cover
  rw [hw] at hcov
  obtain ⟨h₁,h₂⟩ := g.order rate.pos rate.small ht hs (by omega) hcov
  have hroom : ClusterRoom (Fintype.card V) d (Fintype.card I) c δ p :=
    ⟨rate,hk₀,s.pos,h₁⟩
  obtain ⟨f,hf'⟩ := ha V W I H G S L U c ε η p γ (by omega) hk' hw hd hf
    ((Nat.mul_le_mul_right _ g.grow).trans hs) hb hl s (by linarith only [ht,hη]) hγ'
    hroom (g.load hγ hd hs h₂) hx he
  exact ⟨I,inst,ne,U,c,f,by omega,s,hf'⟩

end Papers.Paper01.KimLiu
