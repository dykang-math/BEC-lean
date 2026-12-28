module

public import Papers.Shared.GraphTheory.EmbeddingStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Shared.Regular

open scoped Classical

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
  {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
  {x y z : V} {w v : W} {i : I} {R : Finset V} {C D : V → Finset W} {g : V → W}

variable {b : EmbeddingData H G I}


theorem EmbeddingState.used (s : EmbeddingState b R C g)
    {T : Finset W} (ht : T ⊆ b.U i) :
    (T.card:ℝ) ≤ (T \ R.image g).card + ((rows b.f R i).card:ℝ) := by
  have h : T ∩ R.image g ⊆ (rows b.f R i).image g := by
    intro w hw
    obtain ⟨hw,hg⟩ := Finset.mem_inter.mp hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hg
    refine Finset.mem_image.mpr ⟨y,mem_rows.mpr ⟨hy,?_⟩,rfl⟩
    exact by_contra fun hn => Finset.disjoint_left.mp
      (b.parts.disjoint _ _ hn) (s.part _ hy) (ht hw)
  have h' := (Finset.card_le_card h).trans Finset.card_image_le
  exact_mod_cast (Finset.card_sdiff_add_card_inter T (R.image g)).symm.le.trans
    (Nat.add_le_add_left h' _)

theorem EmbeddingState.anchor (s : EmbeddingState b R C g)
    (hr : R ⊆ b.A) (hx : x ∈ b.A) : b.τ*b.c ≤ ((C x \ R.image g).card:ℝ) := by
  have hx' := b.assignment.sub hx
  have hu := s.used (s.region x hx')
  have h₁ := (Nat.cast_le.mpr (Finset.card_le_card (rows_mono hr))).trans
    (b.assignment.anchors (b.f x))
  have h₂ := b.rates.quota.trans (mul_le_of_le_one_left
    (width_pos b.rates.dense b.d).le b.rates.small)
  have h₃ := width_mono b.rates.dense b.rates.upper
    (show hitsIn H x R ≤ b.d from touched_small b.degree R x)
  have h₄ : b.τ + b.γ ≤ Regular.width b.p (hitsIn H x R) := by
    linarith only [h₂,h₃,b.rates.initial,b.rates.free]
  linarith only [hu,h₁,s.width x hx',mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α:=ℝ) b.c)]

theorem EmbeddingState.remaining (s : EmbeddingState b R C g)
    (h : b.ρ*b.c ≤ ((rows b.f (b.X \ R) i).card:ℝ)) :
    b.ρ*b.c/2 ≤ ((b.U i \ R.image g).card:ℝ) := by
  have he : rows b.f (b.X \ R) i = rows b.f b.X i \ rows b.f R i := by
    ext y
    simp only [mem_rows,Finset.mem_sdiff]
    tauto
  rw [he] at h
  have hh := congrArg (Nat.cast (R:=ℝ)) (Finset.card_sdiff_add_card_eq_card
    (rows_mono (i := i) (f := b.f) s.sub))
  rw [Nat.cast_add] at hh
  linarith only [s.used (i := i) (Finset.Subset.refl _),h,hh,b.assignment.load i,
    Nat.cast_le (α:=ℝ) |>.mpr (b.parts.size i).1,
    mul_le_mul_of_nonneg_right b.extra (Nat.cast_nonneg (α:=ℝ) b.c)]

/-- Once all anchors are placed, every part with a large remaining
    demand contains a row with sufficiently many unused candidates. -/
theorem EmbeddingState.ordinary (s : EmbeddingState b R C g)
    (ha : b.A ⊆ R) (h : b.ρ*b.c ≤ ((rows b.f (b.X \ R) i).card:ℝ)) :
    ∃ x ∈ b.X \ R, b.τ*b.c ≤ ((C x \ R.image g).card:ℝ) := by
  have hsub : rows b.f (b.X \ R) i ⊆ b.ordinary i :=
    rows_mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) ha)
  have hl (y) (hy : y ∈ rows b.f (b.X \ R) i) :
      C y ⊆ b.U i ∧ Regular.width b.p (hitsIn H y R)*b.c ≤ ((C y).card:ℝ) := by
    obtain ⟨hy',he⟩ := b.member (hsub hy)
    rw [← he]
    exact ⟨s.region _ hy',s.width _ hy'⟩
  obtain ⟨x,hx,hx'⟩ := b.rates.available b.degree (s.charge i)
    (b.row_size i) (b.part_size i) Finset.sdiff_subset (s.remaining h) hsub h hl
  refine ⟨x,(mem_rows.mp hx).1,hx'.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  intro w hw
  obtain ⟨hw,hw'⟩ := Finset.mem_inter.mp hw
  exact Finset.mem_sdiff.mpr ⟨hw,(Finset.mem_sdiff.mp hw').2⟩

end Papers.Shared.Regular
