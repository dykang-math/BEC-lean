module

public import Papers.Paper01.Coloring.TestsFromVertices
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

variable {V W I : Type*} [Fintype W] [Fintype I]
  {Γ : SimpleGraph I} [DecidableRel Γ.Adj] {X : I → Finset W}
  {c : W → I} {s a b : ℝ} {T : Finset (Finset V)}

/-- A marked seat requests the neighborhood of its image, not a fixed set. -/
def byColor (V : Type*) (Γ : SimpleGraph I) [DecidableRel Γ.Adj] (X : I → Finset W)
    (c : W → I) : Finset (GraphTest W V) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : I × W => Γ.Adj p.1 (c p.2)).image
    fun p => (X p.1,Sum.inr p.2)

theorem mem_byColor {i : I} {z : W} (h : Γ.Adj i (c z)) :
    (X i,Sum.inr z) ∈ byColor V Γ X c := by
  exact Finset.mem_image.mpr ⟨(i,z),Finset.mem_filter.mpr ⟨by simp,h⟩,rfl⟩

theorem byColor_count (V : Type*) (hc : ∀ x i, x ∈ X i ↔ c x = i)
    {Γ : SimpleGraph I} [DecidableRel Γ.Adj] (x : W) :
    testOccurrences (byColor V Γ X c) x ≤
      ((Γ.neighborFinset (c x)).biUnion X).card + Γ.degree (c x) := by
  let L := Γ.neighborFinset (c x)
  let S := (L.biUnion X).image (fun z => (X (c x),Sum.inr z) : W → GraphTest W V)
  let Q := L.image (fun j => (X j,Sum.inr x) : I → GraphTest W V)
  have ha : Q.card ≤ Γ.degree (c x) :=
    Finset.card_image_le.trans_eq (Γ.card_neighborFinset_eq_degree _)
  apply le_trans _ ((Finset.card_union_le S Q).trans (Nat.add_le_add Finset.card_image_le ha))
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hp
  obtain ⟨⟨i,z⟩,h,rfl⟩ := Finset.mem_image.mp hm
  have hj : Γ.Adj i (c z) := (Finset.mem_filter.mp h).2
  rcases ht with hx|hx
  · have he := (hc x i).mp hx
    subst i
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,Finset.mem_biUnion.mpr
      ⟨c z,(Γ.mem_neighborFinset ..).mpr hj,(hc z _).mpr rfl⟩,rfl⟩)
  have he : z = x := Sum.inr.inj hx
  subst z
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,(Γ.mem_neighborFinset ..).mpr hj.symm,rfl⟩)

def fromSeats (Γ : SimpleGraph I) [DecidableRel Γ.Adj] (X : I → Finset W)
    (c : W → I) (Y : Finset (Finset W)) (T : Finset (Finset V)) : Finset (GraphTest W V) :=
  rectangles Y T ∪ byColor V Γ X c

theorem reverse_tests {Y : Finset (Finset W)} (hi : ∀ i, X i ∈ Y) (hs : 16 ≤ s) (hc : ∀ x i, x ∈ X i ↔ c x = i)
    (hn : ∀ Z ∈ Y, (Z.card:ℝ) ≤ 2*b)
    (ho : ∀ x, (Y.filter fun A => x ∈ A).card ≤ 1)
    (ht : ∀ Z ∈ T, (Z.card:ℝ) ≤ 2*a) (hu : (T.card:ℝ) ≤ s^3)
    (hx : ∀ i, ((X i).card:ℝ) ≤ 2*s) (hg : (Γ.maxDegree:ℝ) ≤ 2*s^2) :
    GraphZ3 4 s b a (fromSeats Γ X c Y T) := by
  constructor
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact fit_rectangles hn ht p h
    obtain ⟨⟨i,z⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨hn _ (hi i),trivial⟩
  intro x
  let L := Γ.neighborFinset (c x)
  have he := (rectangles_count Y T x).trans
    ((Nat.mul_le_mul_right _ (ho x)).trans_eq (one_mul _))
  have hd := ((Nat.cast_le (α := ℝ)).mpr (Γ.degree_le_maxDegree (c x))).trans hg
  have hh : ((L.biUnion X).card:ℝ) ≤ 2*s^2 * (2*s) :=
    (cover_size X (T := L) (fun _ h => Finset.mem_biUnion.mp h) (fun i _ => hx i)).trans
      (mul_le_mul_of_nonneg_right (by rw [show L.card = Γ.degree (c x) from
        Γ.card_neighborFinset_eq_degree _]; exact hd) (by linarith))
  have ht' := (testOccurrences_union_le (rectangles Y T)
    (byColor V Γ X c) x).trans (Nat.add_le_add he (byColor_count V hc (Γ := Γ) x))
  apply ((Nat.cast_le (α := ℝ)).mpr ht').trans
  rw [Nat.cast_add,Nat.cast_add]
  change (T.card:ℝ) + (((L.biUnion X).card:ℝ) + Γ.degree (c x)) ≤ _
  have hp : 1 ≤ s := by linarith
  linarith only [hu,hd,hh,pow_le_pow_right₀ hp (by decide : 2 ≤ 3),
    mul_le_mul_of_nonneg_right hs (pow_nonneg (zero_le_one.trans hp) 3),sq_nonneg s]

end Papers.Paper01.Coloring
