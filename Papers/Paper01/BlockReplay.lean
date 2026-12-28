module

public import Papers.Paper01.RootFailure

@[expose] public section

noncomputable section

namespace Papers.Paper01.Blocks

open scoped Classical
open Papers.Shared.PermutationStats

variable {P X V J : Type*} [Fintype P] [Fintype X] [Fintype V]
  {q : ℝ} {D : Partition P J q} {K : SimpleGraph X} {j k : J}
  {σ ρ : P ≃ X} {τ π : P ≃ V}

/-- Agreement with a draw on the cells exposed by the row graph at the root. -/
structure Replay (D : Partition P J q) (K : SimpleGraph X) (j : J)
    (σ : P ≃ X) (τ : P ≃ V) (ρ : P ≃ X) (π : P ≃ V) : Prop where
  row : ρ ∈ prescription (exposed D K σ j) σ
  col : π ∈ prescription (exposed D K σ j) τ

def Seen (D : Partition P J q) (K : SimpleGraph X) (σ : P ≃ X) (j : J) (U : Finset X) :=
  ∀ x ∈ U, σ.symm x ∈ exposed D K σ j

theorem Replay.symm (h : Replay D K j σ τ ρ π) : Replay D K j ρ π σ τ := by
  constructor
  · rw [exposed_stable D K h.row]
    exact mem_prescription.mpr fun p hp => (mem_prescription.mp h.row p hp).symm
  · rw [exposed_stable D K h.row]
    exact mem_prescription.mpr fun p hp => (mem_prescription.mp h.col p hp).symm

theorem Replay.link (h : Replay D K j σ τ ρ π) (hk : Linked D K σ j k) :
    Linked D K ρ j k := by
  rw [← mem_links, links_stable D K h.row, mem_links]
  exact hk

omit [Fintype V] in
theorem cell_exposed (hk : Linked D K σ j k) :
    D.cell k ⊆ exposed D K σ j := by
  intro p hp
  rw [mem_exposed, (cell_iff _ _ _).mp hp]
  exact hk

theorem Replay.rows (h : Replay D K j σ τ ρ π) (hk : Linked D K σ j k) :
    (D.cell k).image ρ = (D.cell k).image σ :=
  image_eq_on _ fun p hp => mem_prescription.mp h.row p (cell_exposed hk hp)

theorem Replay.cols (h : Replay D K j σ τ ρ π) (hk : Linked D K σ j k) :
    (D.cell k).image π = (D.cell k).image τ :=
  image_eq_on _ fun p hp => mem_prescription.mp h.col p (cell_exposed hk hp)

theorem Replay.rootRows (h : Replay D K j σ τ ρ π) :
    (D.cell j).image ρ = (D.cell j).image σ := h.rows (linked_self D K σ j)

theorem Replay.rootCols (h : Replay D K j σ τ ρ π) :
    (D.cell j).image π = (D.cell j).image τ := h.cols (linked_self D K σ j)

theorem Replay.inverse (h : Replay D K j σ τ ρ π) {x : X}
    (hx : σ.symm x ∈ exposed D K σ j) : ρ.symm x = σ.symm x :=
  ρ.injective (by rw [ρ.apply_symm_apply, mem_prescription.mp h.row _ hx, σ.apply_symm_apply])

theorem Replay.seen (h : Replay D K j σ τ ρ π) {U : Finset X}
    (hu : Seen D K σ j U) : Seen D K ρ j U := by
  intro x hx
  rw [h.inverse (hu x hx), exposed_stable _ _ h.row]
  exact hu x hx

theorem Replay.inter (h : Replay D K j σ τ ρ π) {U : Finset X}
    (hu : Seen D K σ j U) (i : J) :
    U ∩ (D.cell i).image ρ = U ∩ (D.cell i).image σ := by
  change U ∩ rowsAt (D.layout ρ) i = U ∩ rowsAt (D.layout σ) i
  ext x
  rw [Finset.mem_inter, Finset.mem_inter, mem_rows, mem_rows]
  apply and_congr_right
  intro hx
  change D.slot (ρ.symm x) = i ↔ D.slot (σ.symm x) = i
  rw [h.inverse (hu x hx)]

theorem Replay.light (h : Replay D K j σ τ ρ π) {U : Finset X}
    (hu : Seen D K σ j U) (hl : Light (D.layout σ) q U) : Light (D.layout ρ) q U := by
  intro i
  refine ⟨(hl i).1,?_⟩
  change ((U ∩ (D.cell i).image ρ).card : ℝ) ≤ _
  rw [h.inter hu i]
  exact (hl i).2

theorem outside_empty {U : Finset X} (hu : Seen D K σ j U) (hk : ¬ Linked D K σ j k) :
    U ∩ (D.cell k).image σ = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨x,hx⟩
  obtain ⟨hu',hm⟩ := Finset.mem_inter.mp hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
  have he := hu (σ p) hu'
  rw [σ.symm_apply_apply, mem_exposed, (cell_iff _ _ _).mp hp] at he
  exact hk he

variable {G : SimpleGraph X} [DecidableRel G.Adj]
  {tests : Finset (GraphTest X V)} {extra : ExtraEdges X V}

theorem seen_neighbors (hg : G ≤ K) {x : X} (hx : x ∈ (D.cell j).image σ) :
    Seen D K σ j (G.neighborFinset x) := by
  intro y hy
  rw [mem_exposed]
  apply linked_pair D K σ hx _ (hg ((G.mem_neighborFinset _ _).mp hy))
  exact Finset.mem_image.mpr ⟨σ.symm y,cell_self _ _,σ.apply_symm_apply y⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem seen_support {t : GraphTest X V} (ht : t ∈ tests)
    (hm : (t.1 ∩ (D.cell j).image σ).Nonempty) :
    Seen D (star G tests extra) σ j (support t) := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨hu,ha⟩ := Finset.mem_inter.mp hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  intro y hy
  rw [mem_exposed, linked_iff]
  refine ⟨p,hp,y,(mem_close _ _ _).mpr ?_,rfl⟩
  by_cases he : σ p = y
  · exact Or.inl he.symm
  · exact Or.inr ((linkGraph_adj _ _ _ _).mpr (.inr
      ⟨he,t,ht,(mem_support _ _).mpr (.inl hu),hy⟩))

theorem Replay.mass [Fintype J] (h : Replay D K j σ τ ρ π) {U : Finset X}
    (hu : Seen D K σ j U) (Z : Finset V) :
    blockMass (D.layout ρ) π U Z = blockMass (D.layout σ) τ U Z := by
  unfold blockMass
  apply Finset.sum_congr rfl
  intro i _
  change ((U ∩ (D.cell i).image ρ).card : ℝ) * (Z ∩ (D.cell i).image π).card / (D.cell i).card =
    ((U ∩ (D.cell i).image σ).card : ℝ) * (Z ∩ (D.cell i).image τ).card / (D.cell i).card
  rw [h.inter hu i]
  by_cases hl : Linked D K σ j i
  · rw [h.cols hl]
  · rw [outside_empty hu hl]
    simp

theorem Replay.rect [Fintype J] (h : Replay D K j σ τ ρ π) {U : Finset X}
    (hu : Seen D K σ j U) {Z : Finset V} (hv : rectangleViolation (D.layout σ) q U Z τ) :
    rectangleViolation (D.layout ρ) q U Z π := by
  exact ⟨h.light hu hv.1,by rw [h.mass hu]; exact hv.2⟩

theorem Replay.part_eq_on (h : Replay D K j σ τ ρ π) {U : Finset X}
    (hu : Seen D K σ j U) (i : J) : part (D.layout ρ) U i = part (D.layout σ) U i := by
  rw [part_eq, part_eq]
  exact h.inter hu i

theorem Replay.kernel_eq (h : Replay D K j σ τ ρ π) {x : X}
    (hu : Seen D K σ j (G.neighborFinset x)) (p r : P) :
    kernel G (D.layout ρ) x p r = kernel G (D.layout σ) x p r := by
  unfold kernel
  rw [h.part_eq_on hu, h.part_eq_on hu]
  rfl

theorem kernel_outside {x : X} (hu : Seen D K σ j (G.neighborFinset x)) {p r : P}
    (ho : p ∉ exposed D K σ j ∨ r ∉ exposed D K σ j) :
    kernel G (D.layout σ) x p r = 0 := by
  have he (u : P) (hh : u ∉ exposed D K σ j) :
      part (D.layout σ) (G.neighborFinset x) ((D.layout σ).slot u) = ∅ := by
    rw [part_eq]
    exact outside_empty hu (fun he => hh ((mem_exposed D K σ j u).mpr he))
  unfold kernel
  rcases ho with hp|hr
  · rw [he p hp]
    simp [edgePairs]
  · rw [he r hr]
    simp [edgePairs]

theorem Replay.gain_eq (h : Replay D K j σ τ ρ π) {x : X}
    (hu : Seen D K σ j (G.neighborFinset x)) (F : SimpleGraph V) (v : V) :
    gain (D.layout ρ) G F π x v = gain (D.layout σ) G F τ x v := by
  rw [gain_eq_pairStat, gain_eq_pairStat]
  unfold pairStat total
  apply Finset.sum_congr rfl
  rintro ⟨p,r⟩ _
  simp only [pairTerm, h.kernel_eq hu]
  by_cases hp : p ∈ exposed D K σ j
  · by_cases hr : r ∈ exposed D K σ j
    · rw [mem_prescription.mp h.col p hp, mem_prescription.mp h.col r hr]
    · rw [kernel_outside (p:=p) hu (.inr hr), zero_mul, zero_mul]
  · rw [kernel_outside (r:=r) hu (.inl hp), zero_mul, zero_mul]

end Papers.Paper01.Blocks
