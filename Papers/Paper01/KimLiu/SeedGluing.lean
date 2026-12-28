module

public import Papers.Paper01.KimLiu.SeedVisibility

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared

open Balance Draws
variable {V I : Type} [Fintype V] [Fintype I] {H : SimpleGraph V} [DecidableRel H.Adj]
  {R : SimpleGraph I} {X S A P Y U T D : Finset V} {i : I} {x y z u v : V}
  {d m k r h t n : ℕ} {δ e : ℝ} {key : V → V} {f : V → I}

variable {σ τ : V → I}

def HomOn (H : SimpleGraph V) (R : SimpleGraph I) (A : Finset V) (f : V → I) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, H.Adj x y → R.Adj (f x) (f y)

omit [Fintype V] [Fintype I] [DecidableRel H.Adj] in
theorem HomOn.glue {g b : V → I} (h₁ : HomOn H R A f) (h₂ : HomOn H R Y g)
    (hf : ∀ x ∈ A, b x = f x) (hg : ∀ x ∈ Y, b x = g x)
    (ha : ∀ x ∈ A, ∀ y ∈ Y, H.Adj x y → R.Adj (f x) (g y)) :
    HomOn H R (A ∪ Y) b := by
  intro u hu v hv he
  rcases Finset.mem_union.mp hu with h|h <;> rcases Finset.mem_union.mp hv with h'|h'
  · rw [hf _ h,hf _ h'];exact h₁ _ h _ h' he
  · rw [hf _ h,hg _ h'];exact ha _ h _ h' he
  · rw [hg _ h,hf _ h'];exact (ha _ h' _ h he.symm).symm
  rw [hg _ h,hg _ h'];exact h₂ _ h _ h' he

omit [Fintype V] [Fintype I] in
theorem population_glue {g b : V → I} (hd : Disjoint A Y)
    (hf : ∀ x ∈ A, b x = f x) (hg : ∀ x ∈ Y, b x = g x) (i : I) :
    (population (A ∪ Y) b {i}:ℝ) = population A f {i} + (population Y g {i}:ℝ) := by
  have he : (A ∪ Y).filter (fun x => b x ∈ ({i} : Finset I)) =
      A.filter (fun x => f x ∈ ({i} : Finset I)) ∪ Y.filter (fun x => g x ∈ ({i} : Finset I)) := by
    rw [Finset.filter_union,Finset.filter_congr (s := A)
      (q := fun x => f x ∈ ({i} : Finset I)) (fun x hx => by rw [hf _ hx]),
      Finset.filter_congr (s := Y) (q := fun x => g x ∈ ({i} : Finset I))
        (fun x hx => by rw [hg _ hx])]
  rw [population,he,Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)),Nat.cast_add]
  rfl

variable (s : SeedPartition H S A P Y X key d)
include s

theorem SeedPartition.split : X ∪ (A ∪ Y) = Finset.univ \ S ∧
    Disjoint X (A ∪ Y) ∧ Disjoint A Y := by
  rw [← Finset.union_assoc]
  exact ⟨s.cover,Finset.disjoint_union_right.mpr
    ⟨s.disjoint.1,s.disjoint.2.mono_left Finset.subset_union_left⟩,
    s.disjoint.2.mono_left Finset.subset_union_right⟩

theorem SeedPartition.glue (hf : HomOn H R A f) {g : V → I} (hg : HomOn H R X g)
    (hl : ∀ x ∈ X, g x ∈ seedList H R A Y key f σ x) :
    ∃ b, HomOn H R (Finset.univ \ S) b ∧ (∀ x ∈ A, b x = f x) ∧
      ∀ i, (population (Finset.univ \ S) b {i}:ℝ) =
        (population X g {i}:ℝ) + population A f {i} +
          population Y (fun y => σ (key y)) {i} := by
  let a := earlyColors Y key f σ
  have ha : ∀ x ∈ A, a x = f x := fun x hx => s.early_a hx
  have hy : ∀ y ∈ Y, a y = σ (key y) := fun _ h => ite_eq_left h
  have hf' : HomOn H R (A ∪ Y) a :=
    hf.glue (g := fun y => σ (key y)) (fun _ h _ h' e => (s.indep _ h _ h' e).elim) ha hy
      (fun _ h _ h' e => (s.separate h' h e).elim)
  let b := fun x => if x ∈ X then g x else a x
  have h₁ : ∀ x ∈ X, b x = g x := fun _ h => ite_eq_left h
  have h₂ : ∀ x ∈ A ∪ Y, b x = a x := fun _ h => ite_eq_right
    (Finset.disjoint_right.mp s.split.2.1 h)
  rw [← s.split.1]
  refine ⟨b,hg.glue hf' h₁ h₂ (fun _ h => mem_seedList.mp (hl _ h)),fun x hx =>
    (h₂ x (Finset.mem_union_left _ hx)).trans (ha x hx),fun i => ?_⟩
  rw [population_glue s.split.2.1 h₁ h₂,population_glue (g := fun y => σ (key y))
    s.split.2.2 ha hy,add_assoc]

end Papers.Paper01.KimLiu
