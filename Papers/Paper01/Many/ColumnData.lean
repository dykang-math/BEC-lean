module

public import Papers.Paper01.Many.KeepColors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales Table Coloring Papers.Shared.Relabel

variable {k n : ℕ} {ε β α ξ ζ : ℝ}

variable {V W : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


variable {T : V → Finset (Finset V)} {S : Finset f.Node} {A : Finset f.Node}

variable {I : Type*} [Fintype I] {t : I → ℕ} {l : ℕ}

variable {ι : ↥g.Z ↪ I} {C : I → Finset ↥S} {b : ↥g.Z → Finset f.Node} {X : Finset V}

/-- Arbitrary prescribed row matchings of the required sizes. -/
theorem as_surplus (s : Scale ε γ)
    (hc : Centers G ε γ f.Z) (hm : ∀ z ∈ f.Z, Pairs Gᶜ (cluster G ε z) (f.M z))
    (he : ∀ z ∈ f.Z, (f.M z).card = (cluster G ε z).card - D G)
    (ha : 4*γ/ε ≤ a) (ha' : a ≤ ε^60) : Surplus f γ a := by
  have hd := hc.decomposition s
  have hw := width_pos G
  have ht (z) (hz : z ∈ f.Z) := (s.four (hc.low hz)).trans
    (mul_le_mul_of_nonneg_right ha hw.le)
  have hh (z) (hz : z ∈ f.Z) := (hd.parts z hz).size.trans (ht z hz)
  have hp := s.pos
  have hg := s.gamma
  refine ⟨⟨hc,le_trans (by positivity) ha,ha',hm,hh,?_,?_⟩,he⟩
  · intro z hz
    exact ((div_le_iff₀ hw).mp ((hd.parts z hz).cut.trans (ht z hz))).trans_eq
      (by rw [mul_assoc,sq])
  intro z hz
  rw [he _ hz]
  apply le_trans _ (hh z hz)
  rcases le_total (D G) (cluster G ε z).card with hn|hn
  · rw [Nat.cast_sub hn]
    exact le_abs_self _
  rw [Nat.sub_eq_zero_of_le hn,Nat.cast_zero]
  exact abs_nonneg _

theorem prepare_columns (h : Hierarchy (s G F) ε β α ξ)
    (ha : Accuracy (s G F) α ξ ζ) (hp : PaletteAt (s G F) (α^2/4) (2*ζ))
    (hn : Fintype.card V = n) (hw : Fintype.card W = n)
    (hd : D G * D F ≤ n+1)
    (hu : (n:ℝ) ≤ (1 + 2 * delta (d G F)) * ↑(D G * D F))
    (hl : averageDeficit G ≤ delta (d G F)) (hr : 3*β^8 ≤ averageDeficit F)
    (hf : Centers G ε (α^2) f.Z) (hg : Centers F ε (ξ^4) g.Z)
    (hm : ∀ z ∈ f.Z, Pairs Gᶜ (cluster G ε z) (f.M z))
    (he : ∀ z ∈ f.Z, (f.M z).card = (cluster G ε z).card - D G)
    (ho : Ordered f T) : ∃ b X, Columns (s G F) α ξ f g T b X := by
  have sf := as_surplus h.scale_left hf hm he h.left_limit.1 h.left_limit.2
  obtain ⟨g',he',sg⟩ := (hg.decomposition h.scale_right).surplus h.scale_right
    h.right_limit.1 h.right_limit.2
  have sc : Scene (s G F) n ε β α ξ f g' := by
    refine ⟨h,sf,sg,hn,hw,min_le_left ..,min_le_right ..,min_choice ..,hd,?_,?_,hr⟩
    · rw [s_eq_d_add_one,Nat.add_sub_cancel,width,width,mul_assoc,← Nat.cast_mul]
      exact hu
    rwa [s_eq_d_add_one,Nat.add_sub_cancel]
  obtain ⟨b,X,hb⟩ := sc.color_sample ho ha hp
  obtain ⟨b',hb'⟩ := change_matching hb he'
  exact ⟨b',X,hb'⟩

end Papers.Paper01.Many
