module

public import Papers.Paper01.Both.RealSizes
public import Papers.Paper01.Bijections.TableSides
public import Papers.Paper01.Coloring.PaletteSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Papers.Paper01.Both

open scoped Classical
open Papers.Shared.GraphCounts
open Parts Scales Filter

variable {k n : ℕ} {ε β : ℝ}

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {γ a b : ℝ} {f : Frame G ε}

variable [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {g : Frame F ε}


open Papers.Shared.Rounding Tables Table Coloring

variable {O : ↥f.Z → ↥g.Z → Prop} {t : ↥f.Z → ℕ}

/-- Data retained while modifying one direction of the table. -/
structure Margins (β : ℝ) (f : Frame G ε) (g : Frame F ε)
    (O : ↥f.Z → ↥g.Z → Prop) (t : ↥f.Z → ℕ) : Prop where
  account : ∀ i, (line O i).card + t i + f.shortfall i = D G
  total : ∑ i, t i = Fintype.card g.Node
  active : ∀ i, 0 < t i → Active β f g i
  upper : ∀ i, (t i:ℝ) ≤ width G / 16 + 2

structure Near (β : ℝ) (f : Frame G ε) (g : Frame F ε)
    (O : ↥f.Z → ↥g.Z → Prop) (t : ↥f.Z → ℕ) : Prop extends Margins β f g O t where
  regular : ∃ E : Finset ↥f.Z, (E.card:ℝ)+1 ≤ β * Fintype.card ↥f.Z ∧
    ∀ i ∉ E, ∀ j, t j ≤ t i + 1

theorem Margins.transport (m : Margins β f g O t) {O' : ↥f.Z → ↥g.Z → Prop}
    (he : ∀ i, (line O' i).card = (line O i).card) : Margins β f g O' t where
  account i := by rw [he]; exact m.account i
  total := m.total
  active := m.active
  upper := m.upper

theorem Near.transport (m : Near β f g O t) {O' : ↥f.Z → ↥g.Z → Prop}
    (he : ∀ i, (line O' i).card = (line O i).card) : Near β f g O' t :=
  ⟨m.toMargins.transport he,m.regular⟩

theorem Margins.dense (m : Margins β f g O t) (h : Board k n ε β f g) (i : ↥f.Z) :
    Fintype.card ↥g.Z < 2 * (line O i).card := by
  have ha := congrArg (Nat.cast : ℕ → ℝ) (m.account i)
  rw [Nat.cast_add,Nat.cast_add] at ha
  change ((_ : ℝ) + _ + _ = width G) at ha
  have hd : (10000:ℝ) ≤ width G := by
    linarith only [h.range.sized h.real_width,width_pos G,
      mul_le_mul_of_nonneg_right h.range.rate_le (width_pos G).le]
  have he : (Fintype.card ↥g.Z:ℝ) < 2 * (line O i).card := by
    linarith only [ha,hd,h.gap_small i,m.upper i,h.swap.dimensions.2,
      mul_le_mul_of_nonneg_right h.range.rate_le (width_pos G).le]
  exact_mod_cast he

theorem Near.few (m : Near β f g O t) : FewSmall β t := by
  obtain ⟨E,he,ha⟩ := m.regular
  have hs : Finset.univ.filter (fun i => t i + 1 < topSize t) ⊆ E := by
    intro i hi
    by_contra hl
    exact (not_lt_of_ge (show topSize t ≤ t i + 1 from
      Finset.sup_le fun j _ => ha i hl j)) (Finset.mem_filter.mp hi).2
  exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ((le_add_of_nonneg_right
    (by norm_num : (0:ℝ) ≤ 1)).trans he)

theorem Board.near (h : Board k n ε β f g) {E : Finset ↥f.Z} {l : ℝ} {v : ↥f.Z → ℝ}
    {o : ↥f.Z → ℕ} (p : Planned n β f g E l v) (r : Realized (D G) (Fintype.card g.Node)
      f.shortfall v o t) (he : ∀ i, (line O i).card = o i) : Near β f g O t := by
  have hr i := (rounds_iff (p.range i).1).mp (r.classes i)
  refine ⟨⟨fun i => by rw [he]; exact r.account i,r.total,?_,?_⟩,E,p.few,?_⟩
  · intro i hi
    exact p.active i ((p.range i).1.lt_of_ne (fun hz => hi.ne (r.zeros i hz.symm).symm))
  · intro i
    linarith only [(hr i).2,(p.range i).2,h.size_small p.level]
  intro i hi j
  have hx : (t j:ℝ) < (t i:ℝ) + 2 := by
    linarith only [(hr i).1,(hr j).2,p.common i hi,(p.range j).2]
  have : t j < t i + 2 := by exact_mod_cast hx
  omega

end Papers.Paper01.Both
