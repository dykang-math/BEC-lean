module

public import Papers.Paper01.UnitsProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.GraphCounts
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ} {f : Frame G ε} {Z : Finset V} {z x : V}

theorem Scale.four (s : Scale ε γ) (hz : vertexDeficit G z < γ) :
    4*tolerance G ε z ≤ 4*γ/ε * width G := by
  unfold tolerance
  have hw := width_pos G
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz.le hw.le) s.pos.le)
    (by norm_num))
  exact le_of_eq (by ring)

theorem quota_ceiling (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (z : V) (h : PartSpec G ε z) (he : 0 < ε) :
    (quota G (cluster G ε z) : ℝ) ≤ 12*tolerance G ε z + 1 := by
  have ht := (vertexDeficit_mem G z).1
  have hw := width_pos G
  have hp : 0 ≤ tolerance G ε z := by unfold tolerance; positivity
  have ha : 2*(((cluster G ε z).card:ℝ)-width G) +
      boundary G (cluster G ε z) / width G ≤ 12*tolerance G ε z := by
    linarith only [(abs_le.mp h.size).2,h.cut]
  exact (Nat.cast_le.mpr (Nat.ceil_mono ha)).trans (Nat.ceil_lt_add_one (by positivity)).le

/-- Select any requested number of the nonedges certified in each part. -/
theorem select_pairs (s : Scale ε γ) (g : Decomposition G ε γ Z)
    (r : V → ℕ) (hr : ∀ z ∈ Z, r z ≤ quota G (cluster G ε z))
    (h₀ : 4*γ/ε ≤ a) (h₁ : a ≤ ε^60)
    (hc : ∀ z ∈ Z, (r z : ℝ) ≤ a*width G) :
    ∃ f : Frame G ε, f.Z = Z ∧ Candidates f γ a ∧ ∀ z ∈ f.Z, (f.M z).card = r z := by
  have hw := width_pos G
  have hh (z : V) : ∃ M : Finset (V × V), z ∈ Z →
      Pairs Gᶜ (cluster G ε z) M ∧ M.card = r z := by
    by_cases hz : z ∈ Z
    · obtain ⟨M,hM,he,_⟩ := (g.parts z hz).nonedges
      obtain ⟨N,hN,hn⟩ := Finset.exists_subset_card_eq ((hr z hz).trans_eq he.symm)
      exact ⟨N,fun _ => ⟨hM.subset hN,hn⟩⟩
    exact ⟨∅,fun ha => (hz ha).elim⟩
  choose M hm using hh
  have ht (z) (hz : z ∈ Z) := (s.four (g.centers.low hz)).trans
    (mul_le_mul_of_nonneg_right h₀ hw.le)
  have hp := s.pos
  have hg := s.gamma
  refine ⟨⟨Z,M⟩,rfl,⟨g.centers,le_trans (by positivity) h₀,h₁,
    fun z hz => (hm z hz).1,fun z hz => (g.parts z hz).size.trans (ht z hz),?_,?_⟩,
    fun z hz => (hm z hz).2⟩
  · intro z hz
    exact ((div_le_iff₀ hw).mp ((g.parts z hz).cut.trans (ht z hz))).trans_eq
      (by rw [mul_assoc,sq])
  intro z hz
  change ((M z).card : ℝ) ≤ _
  rw [(hm z hz).2]
  exact hc z hz

/-- Full quota in every part, as used to obtain a shortfall in Section 7. -/
structure FullQuota (f : Frame G ε) (γ a : ℝ) : Prop extends Candidates f γ a where
  exact_count : ∀ z ∈ f.Z, (f.M z).card = quota G (cluster G ε z)

theorem Decomposition.full_quota (g : Decomposition G ε γ Z) (s : Scale ε γ)
    (hw : 1 ≤ γ*width G) (ha : 16*γ/ε ≤ a) (ha' : a ≤ ε^60) :
    ∃ f : Frame G ε, f.Z = Z ∧ FullQuota f γ a := by
  have hh : 4*γ/ε ≤ 16*γ/ε := div_le_div_of_nonneg_right
    (by linarith only [s.gamma]) s.pos.le
  have hc (z) (hz : z ∈ Z) : (quota G (cluster G ε z) : ℝ) ≤ a*width G := by
    apply (quota_ceiling G ε z (g.parts z hz) s.pos).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (width_pos G).le)
    have h₁ : 1 ≤ γ/ε * width G := hw.trans (mul_le_mul_of_nonneg_right
      (le_div_self s.gamma.le s.pos (s.small.trans (by norm_num))) (width_pos G).le)
    have ht := s.four (g.centers.low hz)
    rw [mul_div_assoc] at ht ⊢
    linarith only [h₁,ht]
  obtain ⟨f,hf,hp,hm⟩ := select_pairs s g _ (fun _ _ => le_rfl) (hh.trans ha) ha' hc
  exact ⟨f,hf,hp,hm⟩

end Papers.Paper01.Parts
