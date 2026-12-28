module

public import Papers.Paper01.Coloring.TestsFromSeats
public import Papers.Paper01.EmptyConstraints
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Coloring

open scoped Classical
open Papers.Shared.Relabel

open Papers.Shared

variable {V I : Type} [Fintype V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Γ : SimpleGraph I} [DecidableRel Γ.Adj]
  {s γ β L : ℝ} {n : I → ℕ} {T : Finset (Finset V)} {B : V → I → Prop}
  {C : I → Finset V} {F : Finset I}
  {i j : I} {m : ℝ}

/-- Common numerical inputs before choosing which graph goes first. -/
structure SeatBounds (s ζ q a b : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : I → ℕ) (T : Finset (Finset V)) (B : V → I → Prop) : Prop where
  order : Fintype.card (Seat n) = Fintype.card V
  pos : 0 < Fintype.card V
  large : 16 ≤ s
  qpos : 0 < q
  param : GraphParameters s ζ ζ q
  forbid : ForbiddenBounds (Fintype.card V) ζ ζ (seatsForbidden n B)
  left : (G.maxDegree:ℝ) ≤ a
  right : (topSize n:ℝ) ≤ b
  dleft : q^(-(1000:ℝ)) ≤ a
  dright : q^(-(1000:ℝ)) ≤ b
  prod : a*b ≤ (1+q/4)*Fintype.card V
  tri : GraphZ2 (Fintype.card V) ζ ζ G (clubs n)
  tests : ∀ Z ∈ T, (Z.card:ℝ) ≤ 2*a
  first : (Fintype.card I:ℝ) ≤ 2*s → a ≤ 3*s
  second : (topSize n:ℝ) ≤ 2*s → b ≤ 3*s

variable {ζ q a b : ℝ} {s₀ : ℕ}

variable {W : Type} {Y : Finset (Finset W)}

theorem fromVertices_fixed {Z : Finset V} {A : Finset W} (hz : Z ∈ T) (ha : A ∈ Y) :
    (Z,Sum.inl A) ∈ fromVertices G Y T :=
  Finset.mem_union_left _ (mem_rectangles hz ha)

theorem fromVertices_near {A : Finset W} (x : V) (ha : A ∈ Y) :
    (G.neighborFinset x,Sum.inl A) ∈ fromVertices G Y T :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,A),Finset.mem_product.mpr
    ⟨Finset.mem_univ _,ha⟩,rfl⟩)

variable [Fintype W] {X : I → Finset W} {c : W → I}

omit [Fintype V] in
theorem fromSeats_fixed {Z : Finset V} (i : I) (hi : X i ∈ Y) (hz : Z ∈ T) :
    (X i,Sum.inl Z) ∈ fromSeats Γ X c Y T :=
  Finset.mem_union_left _ (mem_rectangles hi hz)

omit [Fintype V] in
theorem fromSeats_near {z : W} (h : Γ.Adj i (c z)) :
    (X i,Sum.inr z) ∈ fromSeats Γ X c Y T :=
  Finset.mem_union_right _ (mem_byColor h)

omit [DecidableRel Γ.Adj] in
theorem SeatBounds.forward (h : SeatBounds s ζ q a b G n T B) (hp : GraphPackingAt 2 4 s₀)
    (hs : (s₀:ℝ) ≤ s) (hk : (Fintype.card I:ℝ) ≤ 2*s)
    (ho : ∀ x, ((T.filter fun Z => x ∈ Z).card:ℝ) ≤ 4*s) :
    Solvable s G Γ n T B := by
  have h₁ : GraphZ1 2 (Fintype.card V) s q a b G (clubs n) :=
    ⟨h.left,((Nat.cast_le (α := ℝ)).mpr clubs_bound).trans h.right, h.dleft,h.dright,
      (h.first hk).trans (by nlinarith only [h.large]),h.prod⟩
  have hf : ForbiddenBounds (Fintype.card V) ζ ζ (fun x y => seatsForbidden n B y x) :=
    ⟨h.forbid.2,h.forbid.1⟩
  have hn := ((Nat.cast_le (α := ℝ)).mpr
    (show (benches n).card ≤ Fintype.card I from
      Finset.card_image_le.trans_eq Finset.card_univ)).trans hk
  have h₃ := forward_tests h.large hn ho h.left (h.first hk) h.tests (bench_fit h.right)
  obtain ⟨e,he,hb,_,ht⟩ := hp s hs ζ ζ q h.param _ h.pos V (Seat n) rfl h.order G
    (clubs n) _ _ _ a b hf h₁ h.tri h₃ (graphZ4_empty_left h.qpos.le
      ((Nat.cast_nonneg _).trans h.left) _)
  refine of_seats e.symm ?_ ?_ ?_ ?_
  · intro x y hxy h'
    apply he _ _ h'
    simpa only [e.apply_symm_apply]
  · intro x
    have hx := hb (e.symm x)
    rwa [e.apply_symm_apply] at hx
  · intro i Z hz
    rw [rectangleHits_symm]
    exact ht (Z,Sum.inl (bench n i)) (fromVertices_fixed hz (bench_mem i))
  intro i z _
  rw [rectangleHits_symm]
  exact ht (G.neighborFinset (e.symm z),Sum.inl (bench n i)) (fromVertices_near _ (bench_mem i))

theorem SeatBounds.reverse (h : SeatBounds s ζ q a b G n T B) (hp : GraphPackingAt 2 4 s₀)
    (hs : (s₀:ℝ) ≤ s) (hn : (topSize n:ℝ) ≤ 2*s)
    (hg : (Γ.maxDegree:ℝ) ≤ 2*s^2) (ht : (T.card:ℝ) ≤ s^3) :
    Solvable s G Γ n T B := by
  have h₁ : GraphZ1 2 (Fintype.card V) s q b a (clubs n) G :=
    ⟨((Nat.cast_le (α := ℝ)).mpr clubs_bound).trans h.right,h.left,h.dright,h.dleft,
      (h.second hn).trans (by nlinarith only [h.large]),(mul_comm ..).trans_le h.prod⟩
  have h₂ : GraphZ2 (Fintype.card V) ζ ζ (clubs n) G := ⟨h.tri.2,h.tri.1⟩
  have h₃ : GraphZ3 4 s b a (fromSeats Γ (bench n) (fun z => z.1) (benches n) T) :=
    reverse_tests (bench_mem (n := n)) h.large (c := fun z : Seat n => z.1) (X := bench n)
    (fun _ _ => mem_bench) (bench_fit (n := n) h.right) (bench_once (c := fun z : Seat n => z.1)
      (bench_source (n := n)) (fun _ _ => mem_bench)) h.tests ht
    (fun i => by rw [bench_card]; exact ((Nat.cast_le (α := ℝ)).mpr (size_le_top n i)).trans hn) hg
  obtain ⟨e,he,hb,_,ht'⟩ := hp s hs ζ ζ q h.param _ h.pos (Seat n) V h.order rfl
    (clubs n) G _ _ _ b a h.forbid h₁ h₂ h₃ (graphZ4_empty_left h.qpos.le
      ((Nat.cast_nonneg _).trans h.right) _)
  exact of_seats e he hb
    (fun i Z hz => ht' (bench n i,Sum.inl Z)
      (fromSeats_fixed i (bench_mem i) hz))
    (fun i z hz => ht' (bench n i,Sum.inr z)
      (fromSeats_near (c := fun a : Seat n => a.1) hz))

theorem SeatBounds.solve (h : SeatBounds s ζ q a b G n T B) (hp : GraphPackingAt 2 4 s₀)
    (hs : (s₀:ℝ) ≤ s) (hd : Divided s n Γ T) : Solvable s G Γ n T B := by
  rcases hd with ⟨hk,ho⟩|⟨hn,hg,ht⟩
  · exact h.forward hp hs hk ho
  exact h.reverse hp hs hn hg ht

end Papers.Paper01.Coloring
