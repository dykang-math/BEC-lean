module

public import Papers.Paper01.Parts.DegreeGroups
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

/-- Parts receiving at least one edge from the given vertex. -/
def Frame.contacts (f : Frame G ε) (x : V) :=
  f.Z.filter (fun z => 0 < into G x (cluster G ε z))

theorem Candidates.contacts_le (h : Candidates f γ a) (s : Scale ε γ) (x : V) :
    (f.contacts x).card ≤ G.degree x := by
  have hd : (f.contacts x : Set V).PairwiseDisjoint (cluster G ε) :=
    fun _ hz _ hy hne => (h.centers.decomposition s).disjoint _
      (Finset.mem_filter.mp hz).1 _ (Finset.mem_filter.mp hy).1 hne
  have hh : ∑ z ∈ f.contacts x, into G x (cluster G ε z) ≤ (G.degree x:ℝ) := by
    have ht := into_le_degree G x ((f.contacts x).biUnion (cluster G ε))
    simp only [into_sum,Finset.sum_biUnion hd] at ht ⊢
    exact ht
  have hm : ∑ _z ∈ f.contacts x, (1:ℝ) ≤ ∑ z ∈ f.contacts x, into G x (cluster G ε z) := by
    apply Finset.sum_le_sum
    intro z hz
    have hp : 0 < into G x (cluster G ε z) := (Finset.mem_filter.mp hz).2
    rw [into] at hp ⊢
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hp)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at hm
  exact Nat.cast_le.mp (hm.trans hh)

theorem Ordered.once (h : Ordered f T) (hz : z ∈ f.Z) (x : V) :
    ((T z).filter fun S => x ∈ S).card ≤ if z ∈ f.contacts x then 1 else 0 := by
  split
  · exact Finset.card_le_one.mpr fun _ ha _ hb =>
      (h z hz).unique (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  rename_i hn
  have he : (T z).filter (fun S => x ∈ S) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro U hu
    obtain ⟨ht,hx⟩ := Finset.mem_filter.mp hu
    exact hn (Finset.mem_filter.mpr ⟨hz,(mem_senders.mp ((h z hz).inside U ht hx)).2⟩)
  rw [he,Finset.card_empty]

theorem Ordered.frequency (h : Ordered f T) (hf : Candidates f γ a) (s : Scale ε γ) (x : V) :
    ∑ z ∈ f.Z, ((T z).filter fun S => x ∈ S).card ≤ G.degree x := by
  apply (Finset.sum_le_sum (fun z hz => h.once hz x)).trans
  rw [Finset.sum_boole]
  exact (Finset.card_le_card (fun _ hu => (Finset.mem_filter.mp hu).2)).trans (hf.contacts_le s x)

theorem local_filter (f : Frame G ε) (T : V → Finset (Finset V)) (z : V) (u : f.Node) :
    ((f.localTests T z).filter fun U => u ∈ U).card ≤
      ∑ x ∈ u.val, ((T z).filter fun U => x ∈ U).card := by
  let B := fun x => (T z).filter fun U => x ∈ U
  have hs : (f.localTests T z).filter (fun U => u ∈ U) ⊆
      (u.val.biUnion B).image f.image := by
    intro S hs
    obtain ⟨ht,hu⟩ := Finset.mem_filter.mp hs
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ht)
    obtain ⟨x,hx,hm⟩ := Frame.mem_image.mp hu
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hU,hm⟩⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans Finset.card_biUnion_le)

theorem Ordered.local_frequency (h : Ordered f T) (hf : Candidates f γ a) (s : Scale ε γ)
    (u : f.Node) :
    ∑ z ∈ f.Z, ((f.localTests T z).filter fun U => u ∈ U).card ≤ 2 * D G := by
  apply (Finset.sum_le_sum fun z _ => local_filter f T z u).trans
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (fun x _ => (h.frequency hf s x).trans
    ((G.degree_le_maxDegree x).trans (Nat.le_succ _)))).trans
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right (D G) (Frame.card_le u)

theorem Ordered.test_frequency (h : Ordered f T) (hf : Candidates f γ a) (s : Scale ε γ)
    (u : f.Node) : ((f.tests T).filter fun U => u ∈ U).card ≤ 2 * D G := by
  rw [Frame.tests,Finset.filter_biUnion]
  exact Finset.card_biUnion_le.trans (h.local_frequency hf s u)

end Papers.Paper01.Parts
