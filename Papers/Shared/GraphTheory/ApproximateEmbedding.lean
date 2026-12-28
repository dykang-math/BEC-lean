module

public import Papers.Shared.GraphTheory.EmbeddingRoom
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


theorem maximal_embedding [Nonempty W] (b : EmbeddingData H G I) :
    ∃ R C g, EmbeddingState b R C g ∧ b.A ⊆ R ∧
      ∀ i, ((rows b.f (b.X \ R) i).card:ℝ) < b.ρ*b.c := by
  let good (R : Finset V) :=
    (R ⊆ b.A ∨ b.A ⊆ R) ∧ ∃ C g, EmbeddingState b R C g
  let sets := Finset.univ.filter good
  have hm (R) : R ∈ sets ↔ good R := by simp [sets]
  have h₀ : ∅ ∈ sets := (hm _).mpr ⟨Or.inl (Finset.empty_subset _),b.start⟩
  obtain ⟨R,hr,hmax⟩ := sets.exists_max_image Finset.card ⟨_,h₀⟩
  obtain ⟨ha,C,g,s⟩ := (hm _).mp hr
  have hstop (x) (hx : x ∈ b.X) (hr : x ∉ R)
      (h : insert x R ⊆ b.A ∨ b.A ⊆ insert x R)
      (hs : b.τ*b.c ≤ ((C x \ R.image g).card:ℝ)) : False := by
    have hh := hmax _ ((hm _).mpr ⟨h,s.extend hx hr hs⟩)
    rw [Finset.card_insert_of_notMem hr] at hh
    omega
  have ha' : b.A ⊆ R := by
    intro x hx
    by_contra hr
    have h := ha.resolve_right (fun h => hr (h hx))
    exact hstop x (b.assignment.sub hx) hr (Or.inl (Finset.insert_subset hx h)) (s.anchor h hx)
  refine ⟨R,C,g,s,ha',?_⟩
  intro i
  by_contra! hi
  obtain ⟨x,hx,hs⟩ := s.ordinary ha' hi
  obtain ⟨hx,hr⟩ := Finset.mem_sdiff.mp hx
  exact hstop x hx hr (Or.inr (ha'.trans (Finset.subset_insert _ _))) hs

/-- A bounded-degree guest with a regular cluster assignment admits
    an injective edge-preserving placement on all but a small fraction.
    Every anchor is included and meets its individual list. -/
theorem approximate_embedding [Nonempty W] (b : EmbeddingData H G I) :
    ∃ R : Finset V, ∃ g : V → W, R ⊆ b.X ∧ b.A ⊆ R ∧ Set.InjOn g R ∧
      (∀ y ∈ R, g y ∈ b.U (b.f y)) ∧ (∀ y ∈ b.A, g y ∈ b.L y) ∧
      (∀ x ∈ R, ∀ y ∈ R, H.Adj x y → G.Adj (g x) (g y)) ∧
      ((b.X \ R).card:ℝ) ≤ b.ρ*Fintype.card W := by
  obtain ⟨R,C,g,s,ha,hb⟩ := maximal_embedding b
  refine ⟨R,g,s.sub,ha,s.inj,s.part,fun y hy => s.lists y (ha hy) hy,s.adj,?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hb i).le
  rw [← Nat.cast_sum,rows_total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_left_comm,← Nat.cast_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b.parts.total) b.rates.fraction.le)

end Papers.Shared.Regular
