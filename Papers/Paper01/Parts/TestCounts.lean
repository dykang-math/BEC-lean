module

public import Papers.Paper01.Parts.GroupFrequency
public import Papers.Paper01.Bijections.TableBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.GraphCounts
open Papers.Shared.Batches Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a L ν : ℝ} {f : Frame G ε} {z x : V} {S U : Finset V}
  {T : V → Finset (Finset V)} {I : Finset f.Node}

open Table

theorem Frame.local_card (f : Frame G ε) (T : V → Finset (Finset V)) (z : V) :
    (f.localTests T z).card ≤ (T z).card :=
  (Finset.card_le_card (Finset.erase_subset ..)).trans Finset.card_image_le

theorem Ordered.local_small (h : Ordered f T) {A : ℕ} (ha : 0 < A)
    (hn : Fintype.card V ≤ 2 * D G * A) (hz : z ∈ f.Z) : (T z).card ≤ 3*A := by
  apply le_of_mul_le_mul_right _ (show 0 < D G from Nat.succ_pos _)
  have hh := h.batch_count hz
  have ht := Nat.mul_le_mul_right (D G) (show 1 ≤ A from ha)
  rw [one_mul] at ht
  nlinarith only [hh,ht,hn]

theorem Ordered.count (h : Ordered f T) {A : ℕ} (ha : 0 < A)
    (hn : Fintype.card V ≤ 2 * D G * A) (hp : f.Z.card ≤ 2*A) :
    (f.tests T).card ≤ 6*A^2 := by
  apply (Finset.card_biUnion_le_card_mul f.Z (f.localTests T) (3*A)
    (fun z hz => (f.local_card T z).trans (h.local_small ha hn hz))).trans
  exact (Nat.mul_le_mul_right (3*A) hp).trans_eq (by ring)

/-- Adjacency of the colors representing distinct parts. -/
def Frame.links (f : Frame G ε) : SimpleGraph ↥f.Z where
  Adj i j := i ≠ j ∧ Touch G (cluster G ε i.val) (cluster G ε j.val)
  symm := by
    constructor
    rintro i j ⟨h,x,hx,y,hy,he⟩
    exact ⟨h.symm,y,hy,x,hx,he.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem Candidates.cluster_upper (h : Candidates f γ a) (s : Scale ε γ) (hz : z ∈ f.Z) :
    (cluster G ε z).card ≤ 2 * D G := by
  have ha : a ≤ 1 := h.small.trans (pow_le_one₀ s.pos.le (s.small.trans (by norm_num)))
  have hb : ((cluster G ε z).card:ℝ) ≤ 2 * width G := by
    linarith only [(abs_le.mp (h.size z hz)).2,mul_le_mul_of_nonneg_right ha (width_pos G).le]
  unfold width at hb
  exact_mod_cast hb

theorem Candidates.link_degree (h : Candidates f γ a) (s : Scale ε γ) (i : ↥f.Z) :
    f.links.degree i ≤ 2 * (D G)^2 := by
  rw [← f.links.card_neighborFinset_eq_degree]
  let U := cluster G ε i.val
  have hs : (f.links.neighborFinset i).image Subtype.val ⊆ U.biUnion f.contacts := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,x,hx,y,hy,he⟩ := (f.links.mem_neighborFinset ..).mp hj
    refine Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨j.property,?_⟩⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y,Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset ..).mpr he,hy⟩⟩)
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  apply hc.trans
  apply (Finset.card_biUnion_le_card_mul U f.contacts (D G) (fun x _ =>
    (h.contacts_le s x).trans ((G.degree_le_maxDegree x).trans (Nat.le_succ _)))).trans
  exact (Nat.mul_le_mul_right _ (h.cluster_upper s i.property)).trans_eq (by ring)

theorem Candidates.link_max (h : Candidates f γ a) (s : Scale ε γ) :
    f.links.maxDegree ≤ 2 * (D G)^2 :=
  f.links.maxDegree_le_of_forall_degree_le _ (h.link_degree s)

end Papers.Paper01.Parts
