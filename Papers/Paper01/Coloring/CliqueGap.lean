module

public import Papers.Paper01.Coloring.MissingPairs
public import Papers.Paper01.Coloring.LargeColors
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S W : Finset V} {m : ℕ} {K D A : ℝ} {b : ℕ → ℝ}

open Papers.Shared.Draws Blocks

variable {γ z f e : ℝ}

def localCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  (edgePairs G (S ∩ G.neighborFinset x) (S ∩ G.neighborFinset x)).card

theorem localCount_mono (h : W ⊆ S) (x : V) :
    localCount G W x ≤ localCount G S x := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨⟨ha,hb⟩,hc⟩ := (mem_edgePairs ..).mp hp
  exact (mem_edgePairs ..).mpr ⟨⟨Finset.inter_subset_inter_right h ha,
    Finset.inter_subset_inter_right h hb⟩,hc⟩

theorem localCount_full (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    localCount G Finset.univ x = t G x := by
  rw [localCount, Finset.univ_inter,neighborhood_pairs]

theorem holes_arithmetic (hk : 0 < K) (hg : γ ≤ 1) (hl : 64 ≤ γ*K)
    (hz : (1-γ/4)*K ≤ z) (ht : z^2 ≤ e + 3*z + 3*f)
    (he : e ≤ (1-γ)*K^2) : γ*K^2/8 ≤ f := by
  have h0 : 64 ≤ K := hl.trans (mul_le_of_le_one_left hk.le hg)
  have ha : 3 ≤ (1-γ/4)*K := by
    linarith only [h0,mul_le_of_le_one_left hk.le hg]
  have hx := mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ z+(1-γ/4)*K-3 by linarith only [hz,ha])
  linarith only [hx,ht,he,sq_nonneg (γ*K),mul_le_mul_of_nonneg_right hl hk.le,hl,hk]

theorem many_gaps (hk : 0 < K) (hg : γ ≤ 1) (hl : 64 ≤ γ*K)
    (hs : ∀ x ∈ S, (localCount G S x:ℝ) ≤ (1-γ)*K^2)
    (hw : W ⊆ S) (hz : (1-γ/4)*K ≤ W.card) :
    γ*K^2/8 ≤ (gaps G W).card := by
  have hp : 0 < W.card := Nat.cast_pos.mp ((mul_pos (by linarith : 0 < 1-γ/4) hk).trans_le hz)
  obtain ⟨x,hx,he⟩ := gaps_lower G (Finset.card_pos.mp hp)
  refine holes_arithmetic hk hg hl hz ?_ ((Nat.cast_le.mpr (localCount_mono hw x)).trans
    (hs x (hw hx)))
  unfold localCount
  exact_mod_cast he

theorem no_large_clique (hk : 0 < K) (hg : γ ≤ 1) (hl : 64 ≤ γ*K)
    (hs : ∀ x ∈ S, (localCount G S x:ℝ) ≤ (1-γ)*K^2)
    (hw : W ⊆ S) (hc : G.IsClique ↑W) : (W.card:ℝ) < (1-γ/4)*K := by
  by_contra! hz
  have he : gaps G W = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hn⟩ := mem_gaps.mp h
    exact hn (mem_zone.mpr (or_iff_not_imp_left.mpr fun hyx => hc hx hy (Ne.symm hyx)))
  have hh := many_gaps hk hg hl hs hw hz
  rw [he,Finset.card_empty,Nat.cast_zero] at hh
  have hpos : 0 < γ := pos_of_mul_pos_left (show 0 < γ*K by linarith) hk.le
  exact (not_lt_of_ge hh) (by positivity)

theorem clique_bound (hk : 0 < K) (hg : γ ≤ 1) (hl : 64 ≤ γ*K)
    (hs : ∀ x, (t G x:ℝ) ≤ (1-γ)*K^2) : (G.cliqueNum:ℝ) < (1-γ/4)*K := by
  obtain ⟨Z,hz,he⟩ := G.exists_isNClique_cliqueNum
  rw [← he]
  exact no_large_clique (G := G) hk hg hl
    (fun x _ => by rw [localCount_full]; exact hs x) (Finset.subset_univ _) hz

end Papers.Paper01.Coloring
