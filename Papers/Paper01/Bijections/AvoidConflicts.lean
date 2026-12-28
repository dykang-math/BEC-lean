module

public import Papers.Paper01.Bijections.ChargeConflicts

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
  {ε γ a T : ℝ}

variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

open Papers.Shared.PermutationStats

variable {p t : J ⊕ W} {u v : W}

variable {k : I} {l : J} {S U Z : Finset V} {Y : Finset W} {α β : ℝ}

open Papers.Shared.Listed

variable {φ : ↥A.fixed ≃ ↥B.fixed} {σ τ : Sampled G F ε A B C}
  {r : Fill A B C} {c : Fill B A (Function.swap C)}

variable {D E : Finset (Tag V W I J)}

theorem Footprint.new_cert (hD : Footprint r c x u D) (hE : Footprint r c y v E)
    (ha : allowed G ε r) (hb : allowed F ε c) (hr : Compliant G F ε r) (hc : Compliant F G ε c)
    (hg : Shape G ε A) (hf : Shape F ε B) (hx : G.Adj x y) (hu : F.Adj u v)
    (φ : ↥A.fixed ≃ ↥B.fixed) : Certificate G F ε A B φ C (D ∪ E) := by
  refine ⟨hD.size.1.mono Finset.subset_union_left,
    (Finset.card_union_le D E).trans (Nat.add_le_add hD.size.2 hE.size.2),
    fun _ _ _ hd => hD.new_row hE ha hb hr hc hf hx hu φ hd,?_⟩
  rw [show reverseTags (D ∪ E) = reverseTags D ∪ reverseTags E from Finset.image_union ..]
  exact fun _ _ _ hd => hD.swap.new_row hE.swap hb ha hc hr hg hu hx φ.symm hd

theorem Avoids.no_conflict (h : Avoids G F ε φ r c) (ha : allowed G ε r) (hb : allowed F ε c)
    (hg : Shape G ε A) (hf : Shape F ε B)
    (hn : New r c x u) (hn' : New r c y v) (hx : G.Adj x y) : ¬ F.Adj u v := by
  intro hu
  obtain ⟨D,hD⟩ := hn.footprint
  obtain ⟨E,hE⟩ := hn'.footprint
  apply h (D ∪ E) (hD.new_cert hE ha hb (h.compliant ha) (h.swap.compliant hb)
    hg hf hx hu φ)
  exact fun d hd => (Finset.mem_union.mp hd).elim (hD.observed d) (hE.observed d)

/-- One simultaneous choice of all row and column bijections gives
a single packing extending the prescribed partial packing. -/
theorem Ready.extend (h : Ready G F ε T A B φ C) (he : Room ε T)
    (hw : Wide ε G) (hw' : Wide ε F) (hs : 8 * 16 * allowance ε ≤ 1 / 4) :
    Extends G F φ := by
  obtain ⟨σ,hσ⟩ := h.avoid_certificates he hw hw' hs
  have ha := sampled_left σ
  have hb := sampled_right σ
  exact h.rows.divided.extend h.cols.divided h.prior (r := left σ) (c := right σ)
    (fun _ _ hn => hσ.agrees ha hb hn)
    (fun _ _ _ _ hn hn' => hσ.no_conflict ha hb h.rows.toShape h.cols.toShape hn hn')

end Papers.Paper01.Table
