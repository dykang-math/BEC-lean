module

public import Papers.Paper01.Many.SampleOrder
public import Papers.Paper01.Parts.GroupFrequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Filter Scales Papers.Shared.PermutationStats

variable {k n : ℕ} {ε β α ξ ζ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


variable {T : V → Finset (Finset V)} {S : Finset f.Node} {A : Finset f.Node}

def watched (f : Frame G ε) (T : V → Finset (Finset V)) : Finset (Finset f.Node) :=
  f.tests T ∪ Finset.univ.image (fun v => f.graph.neighborFinset v)

theorem watched_neighbor (T : V → Finset (Finset V)) (v : f.Node) :
    f.graph.neighborFinset v ∈ watched f T :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem Scene.graph_degree (h : Scene k n ε β α ξ f g) (v : f.Node) :
    f.graph.degree v ≤ D G := by
  have he := (h.left.unit_bounds h.range.scale_left).degree v
  unfold Frame.closed at he
  apply (Nat.cast_le (α := ℝ)).mp
  exact (le_add_of_nonneg_right zero_le_one).trans he

theorem Scene.watch_size (h : Scene k n ε β α ξ f g) (ho : Ordered f T)
    (A : Finset f.Node) (ha : A ∈ watched f T) : (A.card:ℝ) ≤ width G := by
  apply Nat.cast_le.mpr
  rcases Finset.mem_union.mp ha with ha|ha
  · exact ho.test_size h.left.toCandidates h.range.scale_left ha
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  rw [f.graph.card_neighborFinset_eq_degree]
  exact h.graph_degree x

theorem Scene.watch_frequency (h : Scene k n ε β α ξ f g) (ho : Ordered f T) (v : f.Node) :
    (((watched f T).filter fun A => v ∈ A).card:ℝ) ≤ 3*width G := by
  have hs : (watched f T).filter (fun A => v ∈ A) ⊆
      ((f.tests T).filter fun A => v ∈ A) ∪
        (f.graph.neighborFinset v).image (fun v => f.graph.neighborFinset v) := by
    intro A ha
    obtain ⟨ha,hv⟩ := Finset.mem_filter.mp ha
    rcases Finset.mem_union.mp ha with ha|ha
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hv⟩)
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
      ((f.graph.mem_neighborFinset _ _).mpr ((f.graph.mem_neighborFinset _ _).mp hv).symm))
  have ht := (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans (Nat.add_le_add
    (ho.test_frequency h.left.toCandidates h.range.scale_left v) Finset.card_image_le))
  rw [f.graph.card_neighborFinset_eq_degree] at ht
  have hv := h.graph_degree v
  unfold width
  exact_mod_cast (show ((watched f T).filter fun A => v ∈ A).card ≤ 3*D G by omega)

structure UnitSample (ξ ζ : ℝ) (f : Frame G ε) (g : Frame F ε)
    (T : V → Finset (Finset V)) (S : Finset f.Node) : Prop where
  size : Order ξ f g S.card
  count : ∀ A ∈ watched f T,
    |((A ∩ S).card:ℝ) - share ξ f g * A.card| ≤ ζ*quota ξ f g
  edges : ∀ A ∈ watched f T, arcs f.graph (A ∩ S) (A ∩ S) ≤
    share ξ f g ^ 2 * arcs f.graph A A + ζ*(quota ξ f g:ℝ)^2

theorem Scene.unit_sample (h : Scene k n ε β α ξ f g) (ho : Ordered f T)
    (a : Accuracy k α ξ ζ) : ∃ S, UnitSample ξ ζ f g T S := by
  obtain ⟨η,hs,h₁,h₂,_⟩ := h.share_error a
  obtain ⟨l,hl⟩ := h.choose_order
  have H := SampleRange.graph_subset_decidable (V := f.Node) (Z := watched f T)
    (p := share ξ f g) (l := l) f.graph hs ⟨h.share_pos.le,h.share_lt.le⟩
    (h.watch_size ho) (h.watch_frequency ho) hl.fits hl.lower hl.upper
  obtain ⟨S,he,ha⟩ := H
  refine ⟨S,?_,?_,?_⟩
  · rw [he]
    exact hl
  · intro A hm
    exact le_trans (ha A hm).1 h₁
  intro A hm
  apply le_trans (ha A hm).2
  exact add_le_add le_rfl h₂

theorem UnitSample.upper (u : UnitSample ξ ζ f g T S) (h : Scene k n ε β α ξ f g)
    (ho : Ordered f T) (ha : A ∈ watched f T) :
    ((A ∩ S).card:ℝ) ≤ (1+ζ)*quota ξ f g := by
  have hs := mul_le_mul_of_nonneg_left (h.watch_size ho _ ha) h.share_pos.le
  rw [share_mul] at hs
  linarith only [(abs_le.mp (u.count A ha)).2,hs]

theorem UnitSample.arcs_le (u : UnitSample ξ ζ f g T S) (h : Scene k n ε β α ξ f g)
    (v : f.Node) :
    arcs f.graph (f.graph.neighborFinset v ∩ S) (f.graph.neighborFinset v ∩ S) ≤
      (1-α^2/2+ζ)*(quota ξ f g:ℝ)^2 := by
  apply (u.edges _ (watched_neighbor T v)).trans
  rw [arcs_neighborhood,← share_mul]
  linarith only [mul_le_mul_of_nonneg_left ((h.left.unit_bounds h.range.scale_left).edges v)
    (sq_nonneg (share ξ f g))]

theorem Scene.tolerance_le (h : Scene k n ε β α ξ f g) (a : Accuracy k α ξ ζ) :
    ζ ≤ ξ^30 := by
  linarith only [a.small,h.range.lower_sep (by decide : 30 ≤ 30000),h.range.alpha,
    pow_le_of_le_one h.range.alpha.le h.range.alpha_one (by decide : 2 ≠ 0)]

/-- If there are genuine spare colors then no coverage of the sample is needed. -/
theorem UnitSample.remaining (u : UnitSample ξ ζ f g T S) (h : Scene k n ε β α ξ f g)
    (a : Accuracy k α ξ ζ) (ho : Ordered f T) (ha : A ∈ watched f T)
    {X : Finset f.Node} (hx : quota ξ f g = g.Z.card → Disjoint X S) :
    ((A ∩ X).card:ℝ) ≤ gap f g + ξ^30*width G := by
  have hu := h.watch_size ho _ ha
  rw [h.gap_eq]
  by_cases hm : (g.Z.card:ℝ) ≤ ξ^30*width G
  · apply le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
    linarith only [hu,hm]
  have he : quota ξ f g = g.Z.card := max_eq_left (Nat.ceil_le.mpr (le_of_not_ge hm))
  have hb : A ∩ X ⊆ A \ (A ∩ S) := by
    intro x h₀
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp h₀
    exact Finset.mem_sdiff.mpr ⟨h₁,fun hn =>
      Finset.disjoint_left.mp (hx he) h₂ (Finset.mem_inter.mp hn).2⟩
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hb))
  rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,
    Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]
  have hc := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h.share_lt.le)
  rw [sub_mul,sub_mul,share_mul,one_mul,one_mul] at hc
  have hd : (quota ξ f g:ℝ) ≤ width G := Nat.cast_le.mpr h.quota_lt.le
  rw [← he]
  linarith only [hc,(abs_le.mp (u.count A ha)).1,
    mul_le_mul (h.tolerance_le a) hd (Nat.cast_nonneg _) (pow_pos h.range.xi 30).le]

end Papers.Paper01.Many
