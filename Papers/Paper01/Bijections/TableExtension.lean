module

public import Papers.Paper01.Bijections.TableAssignments
public import Papers.Shared.GraphTheory.Packing

@[expose] public section

noncomputable section

namespace Papers.Paper01.Table

open scoped Classical
open Papers.Shared.GraphCounts
open Parts

variable {V W I J : Type*} [Fintype I] [Fintype J]
variable {A : Side V I J} {B : Side W J I} {O C : I → J → Prop}
  {x y : V} {i i' : I} {j j' : J}

variable {u v : W} {z : J ⊕ W} {z' : I ⊕ V}

variable {G : SimpleGraph V} {F : SimpleGraph W}
  {r : Fill A B C} {c : Fill B A (Function.swap C)}
  {φ : ↥A.fixed ≃ ↥B.fixed}

def blocked (G : SimpleGraph V) (F : SimpleGraph W) {X : Finset V} {Y : Finset W}
    (φ : ↥X ≃ ↥Y) (x : V) (y : W) :=
  ∃ a : ↥X, G.Adj a.val x ∧ F.Adj (φ a).val y

omit [Fintype I] [Fintype J] in
theorem blocked_swap {X : Finset V} {Y : Finset W} (f : ↥X ≃ ↥Y) :
    blocked F G f.symm u x ↔ blocked G F f x u := by
  constructor
  · rintro ⟨y,hy,hx⟩
    exact ⟨f.symm y,hx,by simpa only [Equiv.apply_symm_apply]⟩
  rintro ⟨y,hy,hx⟩
  exact ⟨f y,hx,by simpa only [Equiv.symm_apply_apply]⟩

def Partial (G : SimpleGraph V) (F : SimpleGraph W) {X : Finset V} {Y : Finset W}
    (φ : ↥X ≃ ↥Y) :=
  ∀ x y : ↥X, G.Adj x.val y.val → ¬ F.Adj (φ x).val (φ y).val

def Extends (G : SimpleGraph V) (F : SimpleGraph W) {X : Finset V} {Y : Finset W}
    (φ : ↥X ≃ ↥Y) :=
  ∃ e : V ≃ W, Shared.IsPacking G F e ∧ ∀ x : ↥X, e x.val = (φ x).val

def Joined (φ : ↥A.fixed ≃ ↥B.fixed) (r : Fill A B C) (c : Fill B A (Function.swap C))
    (x : V) (u : W) := (∃ a : ↥A.fixed, a.val = x ∧ (φ a).val = u) ∨ New r c x u

theorem Joined.swap (h : Joined φ r c x u) : Joined φ.symm c r u x := by
  rcases h with ⟨a,rfl,rfl⟩|hn
  · exact .inl ⟨φ a,rfl,by rw [Equiv.symm_apply_apply]⟩
  exact .inr hn.swap

theorem Joined.unique (hd : Divided A) (h : Joined φ r c x u)
    (h' : Joined φ r c x v) : u = v := by
  rcases h with ⟨a,rfl,rfl⟩|hn <;> rcases h' with ⟨b,hb,rfl⟩|hn'
  · rw [Subtype.ext hb]
  · exact (hn'.out hd a.property).elim
  · exact (hn.out hd (hb ▸ b.property)).elim
  exact hn.unique hd hn'

theorem Divided.joined (hd : Divided A) (φ : ↥A.fixed ≃ ↥B.fixed)
    (r : Fill A B C) (c : Fill B A (Function.swap C)) (x : V) :
    ∃ u, Joined φ r c x u := by
  by_cases hx : x ∈ A.fixed
  · exact ⟨_,.inl ⟨⟨x,hx⟩,rfl,rfl⟩⟩
  obtain ⟨u,hu⟩ := hd.total r c hx
  exact ⟨u,.inr hu⟩

theorem Divided.realize (ha : Divided A) (hb : Divided B)
    (φ : ↥A.fixed ≃ ↥B.fixed) (r : Fill A B C) (c : Fill B A (Function.swap C)) :
    ∃ e : V ≃ W, ∀ x, Joined φ r c x (e x) := by
  choose f hf using ha.joined φ r c
  have hi : Function.Injective f := by
    intro x y he
    have hy := (hf y).swap
    rw [← he] at hy
    exact (hf x).swap.unique hb hy
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hb.joined φ.symm c r y
    exact ⟨x,(hf x).unique ha hx.swap⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf⟩

/-- The two position families and the prescribed partial packing are
combined into a single bijection on the original vertex sets. -/
theorem Divided.extend (ha : Divided A) (hb : Divided B) (hp : Partial G F φ)
    (h₁ : ∀ x y, New r c x y → ¬ blocked G F φ x y)
    (h₂ : ∀ x y u v, New r c x u → New r c y v → G.Adj x y → ¬ F.Adj u v) :
    Extends G F φ := by
  obtain ⟨e,he⟩ := ha.realize hb φ r c
  refine ⟨e,?_,fun x => (he x.val).unique ha (.inl ⟨x,rfl,rfl⟩)⟩
  intro x y hxy huv
  rcases he x with ⟨a,rfl,ha⟩|hx <;> rcases he y with ⟨b,rfl,hb⟩|hy
  · exact hp a b hxy (by rwa [ha,hb])
  · exact h₁ _ _ hy ⟨a,hxy,by rwa [ha]⟩
  · exact h₁ _ _ hx ⟨b,hxy.symm,by rw [hb]; exact huv.symm⟩
  exact h₂ _ _ _ _ hx hy hxy huv

end Papers.Paper01.Table
