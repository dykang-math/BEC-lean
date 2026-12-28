module

public import Papers.Paper01.KimLiu.MarkedReward
public import Papers.Shared.Combinatorics.WeightedGreedy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

/-- A family of vertex-disjoint marked cliques. -/
structure Fleet {W : Type} (G : SimpleGraph W) (B : Finset W)
    (t : ℕ) (Q : Finset (Marked W)) : Prop where
  ready : ∀ b ∈ Q, b.Ready G t B
  disjoint : (Q : Set (Marked W)).PairwiseDisjoint Marked.block

def taken {W : Type} (Q : Finset (Marked W)) := Q.biUnion Marked.block

def requests {W : Type} (B : Finset W) (t : ℕ) :=
  B ×ˢ (B.powerset.filter fun T => T.card < t)

abbrev Tests (W : Type) := W ⊕ (W × Finset W)

def checks {W : Type} (B : Finset W) (t : ℕ) : Finset (Tests W) :=
  B.disjSum (requests B t)

def service {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj] (b : Marked W) :
    Tests W → ℝ
  | .inl y => miss G y b.block
  | .inr j => if b.Fits G j.1 j.2 then 1 else 0

def requestLevel {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj]
    (B : Finset W) (m : ℕ) (ρ γ : ℝ) : Tests W → ℝ
  | .inl y => (miss G y B:ℝ)/m - ρ
  | .inr _ => γ

variable {W J : Type} {G : SimpleGraph W} [DecidableRel G.Adj]
  {U S T A B : Finset W} {m z r t k e R n N h l K : ℕ}
  {w : W → ℝ} {L M H D C a b : ℝ}

variable {I : Finset J} {v : J → W} {p : J → ℝ} {x y : W}

variable {Q : Finset (Marked W)} {b' : Marked W} {ρ γ : ℝ}

theorem mem_requests {y : W} :
    (y,T) ∈ requests B t ↔ y ∈ B ∧ T ⊆ B ∧ T.card < t := by
  simp [requests]

omit [DecidableRel G.Adj] in
theorem Fleet.subset (fq : Fleet G B t Q) : taken Q ⊆ B := by
  intro x hx
  obtain ⟨b,hb,hx⟩ := Finset.mem_biUnion.mp hx
  exact (fq.ready b hb).sub hx

omit [DecidableRel G.Adj] in
theorem Fleet.size (fq : Fleet G B t Q) : (taken Q).card = t*Q.card := by
  rw [taken,Finset.card_biUnion fq.disjoint,
    Finset.sum_congr rfl (fun b hb => (fq.ready _ hb).clique.card_eq),
    Finset.sum_const,smul_eq_mul,mul_comm]

omit [DecidableRel G.Adj] in
theorem Fleet.enlarge (fq : Fleet G B t Q) (ht : 0 < t)
    (hb : b'.Ready G t (B \ taken Q)) : b' ∉ Q ∧ Fleet G B t (insert b' Q) := by
  have hd : Disjoint b'.block (taken Q) :=
    Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp (hb.sub hx)).2
  have he (b) (h : b ∈ Q) := Finset.disjoint_biUnion_right _ _ _ |>.mp hd b h
  refine ⟨fun h => ?_,?_,?_⟩
  · have eq := disjoint_self.mp (he _ h)
    have := hb.clique.card_eq
    simp [eq] at this
    omega
  · intro b h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact ⟨hb.sub.trans Finset.sdiff_subset,hb.fresh,hb.clique⟩
    exact fq.ready _ h
  rw [Finset.coe_insert]
  exact fq.disjoint.insert fun b h _ => he b h

theorem Fleet.missing (fq : Fleet G B t Q) (x : W) :
    miss G x (taken Q) = ∑ b ∈ Q, miss G x b.block := by
  unfold taken miss
  rw [Finset.filter_biUnion,Finset.card_biUnion]
  exact fun i hi j hj hne => (fq.disjoint hi hj hne).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

omit [DecidableRel G.Adj] in
theorem small_subsets (B : Finset W) (t : ℕ) :
    (B.powerset.filter fun T => T.card ≤ t).card ≤ (B.card+1)^t := by
  induction t with
  | zero =>
    have he : (B.powerset.filter fun T => T.card ≤ 0) = {∅} := by
      ext T
      simp
      exact fun he => he ▸ Finset.empty_subset _
    rw [he]
    simp
  | succ k ih =>
    let A := B.powerset.filter fun T => T.card ≤ k
    let F (x : W) := A.image (insert x)
    have hsub : (B.powerset.filter fun T => T.card ≤ k+1) ⊆ A ∪ B.biUnion F := by
      intro T h
      obtain ⟨ht,hc⟩ := Finset.mem_filter.mp h
      rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · exact Finset.mem_union_left _ (by simp [A])
      have he : T.erase x ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp ht)),
          by have := Finset.card_erase_add_one hx; omega⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_powerset.mp ht hx,
        Finset.mem_image.mpr ⟨_,he,Finset.insert_erase hx⟩⟩)
    have hh : (B.biUnion F).card ≤ B.card*A.card := by
      apply Finset.card_biUnion_le.trans
      simpa only [Finset.sum_const,smul_eq_mul] using
        (Finset.sum_le_sum (s := B) fun x _ => (show (F x).card ≤ A.card from Finset.card_image_le))
    apply (Finset.card_le_card hsub).trans
    rw [pow_succ',add_mul,one_mul,add_comm (_*_)]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih (hh.trans (Nat.mul_le_mul_left _ ih)))

theorem checks_card (B : Finset W) (t : ℕ) :
    (checks B t).card ≤ B.card+B.card*(B.card+1)^t := by
  rw [checks,Finset.card_disjSum,requests,Finset.card_product]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ h => Nat.le_of_lt h))).trans
      (small_subsets B t))) _

end Papers.Paper01.KimLiu
