module

public import Papers.Paper01.Many.SampleGraph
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

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


variable {T : V → Finset (Finset V)} {S : Finset f.Node} {A : Finset f.Node}

variable {I : Type*} [Fintype I] {t : I → ℕ} {l : ℕ}

theorem UnitSample.divided (u : UnitSample ξ ζ f g T S) (h : Scene k n ε β α ξ f g)
    (ho : Ordered f T) (e : EvenSpread t S.card) (hc : Fintype.card I = quota ξ f g)
    (ι : ↥g.Z ↪ I) :
    Divided k t (g.links.map ι) (sampleTests f T S) := by
  rcases h.either with rfl|rfl
  · left
    constructor
    · rw [hc]
      have ht := Nat.cast_le (α := ℝ) |>.mpr h.quota_lt.le
      linarith only [ht,Nat.cast_nonneg (α := ℝ) (D G)]
    intro x
    have hh := (sample_frequency ho h.left.toCandidates h.range.scale_left x).trans
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))
    have he := Nat.cast_le (α := ℝ) |>.mpr hh
    rw [Nat.cast_mul,Nat.cast_ofNat] at he
    convert he using 3
    ext A
    simp
  right
  refine ⟨h.maximum_size u.size e hc,?_,?_⟩
  · exact_mod_cast (padded_degree g.links ι).trans (h.right.link_max h.range.scale_right)
  have hs : (sampleTests f T S).card ≤ 6*(D F)^2 :=
    Finset.card_image_le.trans (h.test_card ho)
  have hd : (6:ℝ) ≤ D F := Nat.ofNat_le_cast.mpr (le_trans (by decide) h.range.count)
  have hh : ((sampleTests f T S).card:ℝ) ≤ 6*(D F:ℝ)^2 := by exact_mod_cast hs
  linarith only [hh,mul_le_mul_of_nonneg_right hd (sq_nonneg (D F:ℝ))]

theorem UnitSample.problem (u : UnitSample ξ ζ f g T S) (h : Scene k n ε β α ξ f g)
    (a : Accuracy k α ξ ζ) (ho : Ordered f T)
    (e : EvenSpread t S.card) (hc : Fintype.card I = quota ξ f g) (ι : ↥g.Z ↪ I) :
    Problem k (α^2/4) (2*ζ) (restricted f.graph S) (g.links.map ι) t
      (sampleTests f T S) (fun _ _ => False) where
  colors := by rw [hc]; exact h.quota_lower
  total := by rw [e.sum,Fintype.card_coe]
  tests Y hy := by rw [hc]; exact u.test h a ho _ hy
  closed x := by rw [hc]; exact u.closed h a ho x
  triangles x := by rw [hc]; exact u.triangles h a x
  few := e.few (mul_nonneg (by norm_num) a.pos.le)
  parity hp ht := by
    rw [Fintype.card_coe] at hp
    exact (e.not_two (by rw [hc]; exact u.size.parity) hp ht).elim
  atVertex x := by
    simp only [row,Finset.filter_false,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) a.pos.le)
      (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  atColor j := by
    simp only [col,Finset.filter_false,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) a.pos.le) (Nat.cast_nonneg _)
  divided := u.divided h ho e hc ι

end Papers.Paper01.Many
