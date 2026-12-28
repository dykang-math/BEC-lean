module

public import Papers.Paper01.KimLiu.WeightCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

def CliqueCap {W : Type} (G : SimpleGraph W) (S : Finset W) (t : ℕ) (w : W → ℝ) (M : ℝ) :=
  ∀ T ⊆ S, G.IsNClique t T → ∑ x ∈ T, w x ≤ M


variable {W : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

/-- Find two high-weight adjacent vertices in a band of size m. -/
theorem weight_edge (hm : 0 < m) (hz : m ≤ R*z) (ha : A.card = m)
    (hr : Robust G m z A) (hl : ∑ x ∈ A, max (a-w x) 0 ≤ D) :
    ∃ U ⊆ A, G.IsNClique 2 U ∧ 2*(m*a - (R:ℝ)*D) ≤ (m:ℝ)*∑ x ∈ U, w x := by
  obtain ⟨T,ht,hc,he⟩ := weight_cut hl hm (C := R) (z := z) (by exact_mod_cast hz)
  obtain ⟨x,hx,y,hy,had⟩ := hr.edge ht (by omega)
  refine ⟨{x,y},Finset.insert_subset (ht hx) (Finset.singleton_subset_iff.mpr (ht hy)),
    G.isNClique_iff.mpr ⟨?_,Finset.card_pair had.ne⟩,?_⟩
  · rw [Finset.coe_insert,Finset.coe_singleton]
    exact SimpleGraph.isClique_pair.mpr fun _ => had
  rw [Finset.sum_pair had.ne]
  linarith only [he x hx, he y hy]

/-- Complete a high-weight edge with k more vertices, avoiding the
    exceptional low-weight tail on the entire ground set. -/
theorem weight_completion (hm : 0 < m) (hn : S.card + e = (k+2)*m) (he : 2*e ≤ m)
    (hd : ∀ x ∈ S, miss G x S ≤ m) (hcap : CliqueCap G S (k+2) w M)
    (hu : U ⊆ S) (hc : G.IsNClique 2 U) (hl : ∑ x ∈ S, max (b-w x) 0 ≤ L) :
    (m:ℝ)*(∑ x ∈ U, w x) + (k:ℝ)*(m*b - 2*L) ≤ m*M := by
  obtain ⟨T,ht,hc',hh⟩ := weight_cut hl hm (C := 2) (z := m-e)
    (by exact_mod_cast (show m ≤ 2*(m-e) by omega))
  have hsize (i : ℕ) (hi : i < 2+k) : i*m < T.card := by
    have h₁ := Nat.mul_le_mul_right m (show i ≤ k+1 by omega)
    rw [add_mul,one_mul] at h₁
    rw [add_mul] at hn
    omega
  obtain ⟨A,ha,hdis,hA,htot⟩ := pool_extend hu hc
    (fun x hx => (miss_mono G x ht).trans (hd x hx)) ht hsize
  rw [add_comm 2] at htot
  have h₁ := hcap _ (Finset.union_subset hu (ha.trans ht)) htot
  rw [Finset.sum_union hdis] at h₁
  have h₂ : ∑ _ ∈ A, ((m:ℝ)*b - 2*L) ≤ ∑ x ∈ A, m*w x :=
    Finset.sum_le_sum fun x hx => sub_le_iff_le_add.mpr (hh x (ha hx))
  rw [Finset.sum_const,nsmul_eq_mul,hA,← Finset.mul_sum] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m),h₂]

/-- Loss multiplier for cliques with k+1 vertices. -/
def lossFactor (R : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 =>
    let C := lossFactor R k
    1 + C + (k+1:ℝ)*(1+2*R+2*k*(1+C))

theorem lossFactor_pos (R k : ℕ) : 0 < lossFactor R k := by
  induction k with
  | zero => simp [lossFactor]
  | succ k ih => rw [lossFactor]; positivity

end Papers.Paper01.KimLiu
