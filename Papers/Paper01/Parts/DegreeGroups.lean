module

public import Papers.Shared.Combinatorics.Consecutive
public import Papers.Paper01.Parts.HeavyCounts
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

/-- Only positive degrees outside the part need to be sorted. -/
def senders (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :=
  Cᶜ.filter fun x => 0 < into G x C

theorem mem_senders : x ∈ senders G S ↔ x ∉ S ∧ 0 < into G x S := by
  simp [senders]

theorem senders_degree (h : x ∈ senders G S) : 1 ≤ into G x S := by
  have ha := (mem_senders.mp h).2
  rw [into] at ha ⊢
  exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp ha)

theorem senders_arcs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    arcs G (senders G S) S = boundary G S := by
  rw [boundary,arcs_symm G S]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hh
  exact le_antisymm (le_of_not_gt (fun hi => hh (Finset.mem_filter.mpr ⟨hx,hi⟩)))
    (into_nonneg _ _ _)

theorem senders_count (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ((senders G S).card:ℝ) ≤ boundary G S := by
  have ht := Finset.sum_le_sum (s := senders G S) (fun _ hx => senders_degree hx)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht.trans_eq (senders_arcs G S)

def Ordered (f : Frame G ε) (T : V → Finset (Finset V)) :=
  ∀ z ∈ f.Z, Groups (senders G (cluster G ε z))
    (fun x => into G x (cluster G ε z)) (D G) (T z)

theorem Frame.grouping (f : Frame G ε) : ∃ T, Ordered f T := by
  have hp : 0 < D G := Nat.succ_pos _
  have hx (z : V) := consecutive (A := senders G (cluster G ε z)) hp
    (fun x _ => into_nonneg G x (cluster G ε z))
  choose T ht using hx
  exact ⟨T,fun z _ => ht z⟩

def Frame.localTests (f : Frame G ε) (T : V → Finset (Finset V)) (z : V) :=
  ((T z).image f.image).erase ∅

def Frame.tests (f : Frame G ε) (T : V → Finset (Finset V)) :=
  f.Z.biUnion (f.localTests T)

theorem Ordered.test_size (h : Ordered f T) (hf : Candidates f γ a) (s : Scale ε γ)
    {Z : Finset f.Node} (hz : Z ∈ f.tests T) : Z.card ≤ D G := by
  obtain ⟨z,hz',hm⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hm)
  exact (hf.image_card s _).trans ((h z hz').size U hu).2

theorem Ordered.batch_count (h : Ordered f T) (hz : z ∈ f.Z) :
    (T z).card * D G ≤ Fintype.card V + D G :=
  (h z hz).count.trans (Nat.add_le_add_right (Finset.card_le_univ _) _)

theorem Ordered.local_count (h : Ordered f T) (hf : Candidates f γ a) (s : Scale ε γ)
    (hz : z ∈ f.Z) : (T z).card ≤ 2*D G := by
  have hh := h z hz
  have hc := (Nat.cast_le (α := ℝ)).mpr hh.count
  rw [Nat.cast_add,Nat.cast_mul] at hc
  have ha : a ≤ 1 := hf.small.trans (pow_le_one₀ s.pos.le (s.small.trans (by norm_num)))
  have hb := (senders_count G (cluster G ε z)).trans ((hf.cut z hz).trans
    (mul_le_of_le_one_left (sq_nonneg _) ha))
  have h₁ : (1:ℝ) ≤ width G := by rw [width_eq]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hd : ((T z).card:ℝ) ≤ 2*width G := by
    apply le_of_mul_le_mul_right _ (width_pos G)
    unfold width at *
    linarith only [hb,hc,mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ D G from Nat.cast_nonneg _)]
  unfold width at hd
  exact_mod_cast hd

end Papers.Paper01.Parts
