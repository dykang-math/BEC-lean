module

public import Papers.Paper01.Coloring.ClassRelabel
public import Papers.Paper01.Coloring.PaletteLimits
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {V I : Type*} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}

open Filter

/-- Conditions used for the final assignment of the frequent classes. -/
structure Ready (s L β : ℝ) : Prop extends SmallScale s L β where
  largeL : 2 ≤ L
  betaPos : 0 < β
  slow7 : L^7 ≤ s
  tiny : β*L^8 ≤ 1/32

theorem Regime.ready {α : Type*} {l : Filter α} {f g b : α → ℝ} (h : Regime l f g b) :
    ∀ᶠ i in l, Ready (f i) (cutoff (g i)) (b i) := by
  filter_upwards [h.small,h.diverges.eventually (eventually_ge_atTop 2),h.beta,
    h.slow 7 (by decide),h.tiny 8 (by decide) (by norm_num : (0:ℝ) < 1/32)]
    with i hi hl hp hs ht
  exact ⟨hi,hl,hp,hs,ht⟩

theorem Ready.one (h : Ready s L β) : 1 ≤ L := by linarith [h.largeL]

theorem Ready.rare (h : Ready s L β) : β*L^7 ≤ 1/32 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 7 ≤ 8))
    h.betaPos.le).trans h.tiny

theorem Ready.beta_small (h : Ready s L β) : β ≤ 1/32 :=
  (le_mul_of_one_le_right h.betaPos.le (one_le_pow₀ h.one)).trans h.rare

theorem Ready.level (h : Ready s L β) : 6 ≤ level s := by
  unfold Coloring.level
  nlinarith only [h.log]

theorem Problem.pos (h : Problem s γ β G Γ n T B) (hs : 0 < s) :
    0 < Fintype.card I := Nat.cast_pos.mp ((Real.sqrt_pos.mpr hs).trans_le h.colors)

theorem Problem.small (h : Problem s γ β G Γ n T B) (hs : Ready s L β)
    (ht : ∅ ∉ T) (hn : 2 ≤ topSize n) (hm : (Fintype.card V:ℝ) ≤ L*Fintype.card I) :
    SmallClasses s L β Γ n T :=
  ⟨h.pos (by linarith [hs.large]),h.total,hn,h.few,h.divided,ht,hm⟩

theorem SmallClasses.max_size (h : SmallClasses s L β Γ n T) (hs : Ready s L β) :
    (topSize n:ℝ) ≤ 3*L :=
  (h.few.max_le hs.beta (by have := h.two; omega) h.colors
    (by rw [h.total]; exact h.mean)).trans (by linarith [hs.one])

/-- The bucket is indexed by size, not by a particular color. -/
def bucket (n : I → ℕ) (a : ℕ) := Finset.univ.filter fun i => n i = a

def popular (L : ℝ) (n : I → ℕ) :=
  Finset.univ.filter fun i =>
    topSize n ≤ n i+1 ∧ Fintype.card I/L^7 ≤ ((bucket n (n i)).card:ℝ)

theorem mem_bucket {a : ℕ} {i : I} : i ∈ bucket n a ↔ n i = a := by simp [bucket]

theorem mem_popular {i : I} : i ∈ popular L n ↔
    topSize n ≤ n i+1 ∧ Fintype.card I/L^7 ≤ ((bucket n (n i)).card:ℝ) := by
  simp only [popular,Finset.mem_filter,Finset.mem_univ,true_and]

theorem popular_peers {i : I} (hi : i ∈ popular L n) :
    Fintype.card I/L^7 ≤ ((peers (popular L n) n i).card:ℝ) := by
  apply (mem_popular.mp hi).2.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  have he := mem_bucket.mp hj
  exact Finset.mem_filter.mpr ⟨mem_popular.mpr (by rw [he]; exact mem_popular.mp hi),he⟩

/-- Only the classes indexed outside popular have fixed colors at this point. -/
structure Prepared (s L : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (Γ : SimpleGraph I)
    (n : I → ℕ) (T : Finset (Finset V)) (B : V → I → Prop)
    (C : I → Finset V) : Prop extends Partition s G n T C where
  sparse : ∀ i, ((row (conflict s G C).Adj i).card:ℝ) ≤ (s^7)⁻¹*Fintype.card I
  fixed : ∀ i ∉ popular L n, Permitted B C i i
  compatible : ∀ i ∉ popular L n, ∀ j ∉ popular L n, Γ.Adj i j → Compatible s G (C i) (C j)

theorem Problem.finish (h : Problem s γ β G Γ n T B) (hc : SmallClasses s L β Γ n T)
    (hs : Ready s L β) (hp : Prepared s L G Γ n T B C) : Solvable s G Γ n T B := by
  have hg := (h.divided.bounds hs.toSmallScale hc.nonempty hc.mean).2
  refine h.relabel hp.toPartition hs.betaPos.le hp.sparse hg ?_ hp.fixed hp.compatible
  intro i hi
  exact (relabel_budget hs.large (Nat.cast_pos.mpr hc.colors) hs.one hs.slow7
    hs.betaPos.le hs.tiny (hc.max_size hs)).trans_le (popular_peers hi)

end Papers.Paper01.Coloring
