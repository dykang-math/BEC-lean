module

public import Papers.Paper01.Parts.HeavyParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ} {f : Frame G ε}
  {z x y : V} {u v : f.Node} {i : V × V}

def exteriorHeavy (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (z : V) :=
  (cluster G ε z)ᶜ.filter (fun v => Heavy G ε v z)

theorem Scale.exterior_count (s : Scale ε γ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) :
    ((exteriorHeavy G ε z).card : ℝ) ≤ boundary G (cluster G ε z) / (ε^15 * width G) := by
  have hn := Finset.sum_le_sum (s := exteriorHeavy G ε z) (fun v hv =>
    (show ε^15 * width G < into G v (cluster G ε z) from (Finset.mem_filter.mp hv).2).le)
  rw [Finset.sum_const,nsmul_eq_mul] at hn
  rw [le_div_iff₀ (mul_pos (pow_pos s.pos 15) (width_pos G)),boundary,arcs_symm]
  exact hn.trans (arcs_mono G (Finset.filter_subset ..) (Finset.Subset.refl _))

theorem Candidates.heavy_count (h : Candidates f γ a) (s : Scale ε γ) (hz : z ∈ f.Z) :
    ((f.heavyAt z).card : ℝ) ≤ (f.M z).card + boundary G (cluster G ε z) / (ε^15*width G) := by
  have ht : f.heavyAt z ⊆ f.image (cluster G ε z) ∪ f.image (exteriorHeavy G ε z) := by
    intro u hu
    obtain ⟨_,x,hx,he⟩ := Finset.mem_filter.mp hu
    by_cases hc : x ∈ cluster G ε z
    · exact Finset.mem_union_left _ (Frame.mem_image.mpr ⟨x,hx,hc⟩)
    exact Finset.mem_union_right _ (Frame.mem_image.mpr
      ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hc,he⟩⟩)
  have hl := (Finset.card_le_card ht).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (h.image_cluster s hz) (h.image_card s _)))
  apply (Nat.cast_le.mpr hl).trans
  rw [Nat.cast_add]
  exact add_le_add le_rfl (s.exterior_count G z)

theorem Candidates.per_part (h : Candidates f γ a) (s : Scale ε γ) (hz : z ∈ f.Z) :
    ((f.heavyAt z).card : ℝ) ≤ 2*a*rate ε*width G := by
  have hb := width_pos G
  have h₀ := h.nonneg
  have ha := mul_le_mul_of_nonneg_left s.rate_ge (mul_nonneg h₀ hb.le)
  have he : boundary G (cluster G ε z) / (ε^15*width G) ≤ a*width G*rate ε := by
    rw [div_le_iff₀ (mul_pos (pow_pos s.pos 15) hb)]
    apply (h.cut z hz).trans_eq
    have hp := (pow_pos s.pos 15).ne'
    rw [rate,mul_assoc (a*width G),← mul_assoc (ε^15)⁻¹,inv_mul_cancel₀ hp,one_mul,sq,mul_assoc]
  linarith only [h.heavy_count s hz,h.count z hz,ha,he]

theorem Candidates.shared_bound (h : Candidates f γ a) (s : Scale ε γ) (u : f.Node) :
    ((f.shared u).card : ℝ) ≤ 4*a*rate ε^2*width G := by
  have hn := h.nonneg
  have hr := zero_le_one.trans s.rate_ge
  have hb := width_pos G
  rw [Frame.shared]
  apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (Finset.sum_le_sum (fun z hz => h.per_part s (Finset.mem_filter.mp hz).1)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h.frequency s u) (by positivity :
    0 ≤ 2*a*rate ε*width G)).trans_eq (by ring)

theorem Candidates.heavy_sum (h : Candidates f γ a) (s : Scale ε γ) :
    ∑ z ∈ f.Z, ((f.heavyAt z).card : ℝ) ≤ 2*rate ε*Fintype.card f.Node := by
  have hc := Finset.sum_le_sum (s := Finset.univ) fun u _ => h.frequency s u
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at hc
  simp only [Frame.heavyAt,Frame.heavyParts,← Finset.sum_boole] at hc ⊢
  rw [Finset.sum_comm]
  exact hc

end Papers.Paper01.Parts
