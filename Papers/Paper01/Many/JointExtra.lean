module

public import Papers.Paper01.Many.JointBans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Many

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Table Scales

variable {k n : ℕ} {ε β α ξ : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}

variable {T : V → Finset (Finset V)} {X : Finset V}
  {b : ↥g.Z → Finset f.Node} {O : ↥f.Z → ↥g.Z → Prop} {v : ↥f.Z → ℕ}

open Papers.Shared.Relabel

def extraFans (f : Frame G ε) (X : Finset V) (v : ↥f.Z → ℕ) :
    Point X v → Finset (Point X v)
  | .inl _ => ∅
  | .inr z => sideSet X v (Finset.univ.filter fun x => Heavy G ε x z.1.val)

theorem fan_iff {i : ↥f.Z} {j : Fin (v i)} {x : ↥X} :
    Sum.inl x ∈ extraFans f X v (seat i j) ↔ Heavy G ε x.val i.val := by
  rw [seat,extraFans,mem_sideSet]
  simp

theorem fan_clear (f : Frame G ε) (X : Finset V) (v : ↥f.Z → ℕ) (z : Point X v) :
    z ∉ extraFans f X v z := by
  rcases z with x|⟨i,j⟩
  · exact Finset.notMem_empty _
  rw [extraFans,mem_sideSet]
  simp

theorem Grid.fan_out (m : Grid k n ε β α ξ f g T b X O v) (z : Point X v) :
    ((extraFans f X v z).card:ℝ) ≤ (ξ^25)^1000 * jointCap ξ g := by
  have hr := zero_lt_one.trans_le m.scene.range.scale_left.rate_ge
  apply le_trans _ m.scene.extra_cost
  rcases z with x|⟨i,j⟩
  · rw [extraFans,Finset.card_empty,Nat.cast_zero]
    have := width_pos G
    have := m.scene.range.alpha
    positivity
  rw [extraFans,sideSet_card]
  apply le_trans _ (m.scene.left.per_part m.scene.range.scale_left i.property)
  apply Nat.cast_le.mpr
  apply (m.singleton_card _).trans
  apply Finset.card_le_card
  intro u hu
  obtain ⟨y,hy,hheavy⟩ := Frame.mem_image.mp (Finset.mem_inter.mp hu).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,(Finset.mem_filter.mp hheavy).2⟩

theorem Grid.fan_in (m : Grid k n ε β α ξ f g T b X O v) (z : Point X v) :
    ((Finset.univ.filter fun a => z ∈ extraFans f X v a).card:ℝ) ≤
      jointCap ξ g / ξ^25 := by
  have h := m.scene
  have hp := (mul_pos (pow_pos h.range.beta 8) (width_pos G)).trans_le h.cap_lo
  have hx := pow_pos h.range.xi 25
  rcases z with x|⟨i,j⟩
  · let u := f.single x.val (m.cols.paint.outside x.property)
    let A := Finset.univ.filter fun i : ↥f.Z => f.heavy u i.val
    refine (cover_size (T := A) (seatsOf X v) ?_ (fun i _ => by
      rw [seatsOf_card]; exact m.clique_cap i)).trans ?_
    · rintro (y|⟨i,j⟩) hy
      · exact False.elim (Finset.notMem_empty _ (Finset.mem_filter.mp hy).2)
      have he : Sum.inl x ∈ extraFans f X v (seat i j) := (Finset.mem_filter.mp hy).2
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.val,Finset.mem_singleton_self _,
        fan_iff.mp he⟩,seat_mem ..⟩
    apply (mul_le_mul_of_nonneg_right (heavy_indices h.left.toCandidates
      h.range.scale_left u) hp.le).trans
    rw [le_div_iff₀ hx,mul_right_comm]
    exact mul_le_of_le_one_left hp.le h.range.unit_rate
  have he : (Finset.univ.filter fun a =>
      (Sum.inr ⟨i,j⟩ : Point X v) ∈ extraFans f X v a) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    have ha' := (Finset.mem_filter.mp ha).2
    rcases a with x|⟨l,s⟩
    · exact Finset.notMem_empty _ ha'
    obtain ⟨_,_,he⟩ := mem_sideSet.mp ha'
    cases he
  rw [he,Finset.card_empty,Nat.cast_zero]
  exact (div_pos hp hx).le

theorem Grid.fans (m : Grid k n ε β α ξ f g T b X O v) :
    ExtraEdgeBounds (ξ^25) (jointCap ξ g) (extraFans f X v) := by
  refine ⟨fun z => ⟨fan_clear f X v z,m.fan_out z⟩, fun z => ?_⟩
  apply le_trans _ (m.fan_in z)
  apply le_of_eq
  congr 3

end Papers.Paper01.Many
