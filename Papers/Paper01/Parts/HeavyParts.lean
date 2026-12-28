module

public import Papers.Paper01.Parts.Representation
public import Papers.Paper01.LinkGraph
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ} {f : Frame G ε}
  {z x y : V} {u v : f.Node} {i : V × V}

/-- Factor appearing in both directions of the incidence count. -/
def rate (ε : ℝ) := (ε^15)⁻¹

theorem rate_sq (ε : ℝ) : rate ε ^ 2 = (ε^30)⁻¹ := by
  rw [rate,inv_pow,← pow_mul]

theorem Scale.rate_ge (s : Scale ε γ) : 1 ≤ rate ε :=
  one_le_inv₀ (pow_pos s.pos _)|>.mpr (pow_le_one₀ s.pos.le (s.small.trans (by norm_num)))

theorem Scale.fifteen (s : Scale ε γ) : ε^15 ≤ ε :=
  pow_le_of_le_one s.pos.le (s.small.trans (by norm_num)) (by decide)

theorem Scale.thirty (s : Scale ε γ) : 32*ε^30 ≤ ε^15 := by
  have he : ε^15 ≤ 1/32 := s.fifteen.trans s.small
  rw [show ε^30 = ε^15*ε^15 from pow_add ε 15 15]
  linarith only [mul_le_mul_of_nonneg_right he (pow_pos s.pos 15).le]

theorem Candidates.rate_budget (h : Candidates f γ a) (s : Scale ε γ) :
    a * rate ε ^ 2 ≤ ε^30 := by
  rw [rate_sq,← div_eq_mul_inv,div_le_iff₀ (pow_pos s.pos 30),← pow_add]
  exact h.small

theorem Scale.heavy_inside (s : Scale ε γ) (hz : vertexDeficit G z < γ)
    (hx : x ∈ cluster G ε z) : Heavy G ε x z := by
  apply lt_of_lt_of_le _ (s.internal hz hx)
  exact mul_lt_mul_of_pos_right (by linarith only [s.small,s.fifteen]) (width_pos G)

def Frame.heavyAt (f : Frame G ε) (z : V) := Finset.univ.filter (fun u => f.heavy u z)
def Frame.heavyParts (f : Frame G ε) (u : f.Node) := f.Z.filter (f.heavy u)
def Frame.shared (f : Frame G ε) (u : f.Node) := (f.heavyParts u).biUnion f.heavyAt

theorem Frame.mem_shared : v ∈ f.shared u ↔ f.common u v := by
  simp [shared,heavyParts,heavyAt,common,and_assoc]

theorem Candidates.cluster_heavy (h : Candidates f γ a) (s : Scale ε γ)
    (hz : z ∈ f.Z) (hx : x ∈ u.val) (hc : x ∈ cluster G ε z) :
    f.heavy u z := ⟨x,hx,s.heavy_inside (h.centers.low hz) hc⟩

theorem Candidates.vertex_frequency (h : Candidates f γ a) (s : Scale ε γ) (x : V) :
    ((f.Z.filter (Heavy G ε x)).card : ℝ) < rate ε := by
  let Z := f.Z.filter (Heavy G ε x)
  have hd : (Z : Set V).PairwiseDisjoint (cluster G ε) :=
    fun _ hz _ hy hne => (h.centers.decomposition s).disjoint _
      (Finset.mem_filter.mp hz).1 _ (Finset.mem_filter.mp hy).1 hne
  have hh : ∑ z ∈ Z, into G x (cluster G ε z) < width G := by
    have ht := (into_le_degree G x (Z.biUnion (cluster G ε))).trans_lt (degree_lt_width G x)
    simp only [into_sum,Finset.sum_biUnion hd] at ht ⊢
    exact ht
  have he := Finset.sum_le_sum (s := Z) (fun z hz =>
    (show ε^15*width G < into G x (cluster G ε z) from (Finset.mem_filter.mp hz).2).le)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at he
  rw [rate,← one_div,lt_div_iff₀ (pow_pos s.pos 15)]
  exact lt_of_mul_lt_mul_right ((he.trans_lt hh).trans_eq (one_mul _).symm) (width_pos G).le

theorem Candidates.frequency (h : Candidates f γ a) (s : Scale ε γ) (u : f.Node) :
    ((f.heavyParts u).card : ℝ) ≤ 2*rate ε := by
  have hc : f.heavyParts u ⊆ u.val.biUnion (fun x => f.Z.filter (Heavy G ε x)) := by
    intro z hz
    obtain ⟨hz,x,hx,he⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hz,he⟩⟩
  apply (Nat.cast_le.mpr (Finset.card_le_card hc)).trans
  apply (Blocks.card_biUnion_real _ _ (fun x _ => (h.vertex_frequency s x).le)).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Frame.card_le u)
    (zero_le_one.trans s.rate_ge)

end Papers.Paper01.Parts
