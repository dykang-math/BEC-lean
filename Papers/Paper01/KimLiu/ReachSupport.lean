module

public import Papers.Paper01.KimLiu.ManyReduction

@[expose] public section

noncomputable section

namespace Papers.Paper01.KimLiu

open scoped Classical
open Papers.Shared


variable {V : Type} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {S : Finset V} {x y : V} {t r : ℕ}

theorem reach_concat (hx : x ∈ reach H S r) (hy : y ∈ reach H {x} t) :
    y ∈ reach H S (r+t) := by
  induction t generalizing y with
  | zero => rwa [show y = x from Finset.mem_singleton.mp hy]
  | succ t ih =>
    obtain ⟨z,hz,he⟩ := mem_reach.mp hy
    exact mem_reach.mpr ⟨z,ih hz,he⟩

theorem reach_reverse (hy : y ∈ reach H {x} t) : x ∈ reach H {y} t := by
  induction t generalizing y with
  | zero => exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp hy).symm
  | succ t ih =>
    obtain ⟨z,hz,he⟩ := mem_reach.mp hy
    have hy : z ∈ reach H {y} 1 :=
      mem_reach.mpr ⟨y,Finset.mem_singleton_self _,he.imp Eq.symm SimpleGraph.Adj.symm⟩
    rw [Nat.add_comm]
    exact reach_concat hy (ih hz)

theorem reach_disjoint (h : y ∉ reach H {x} (t+r)) :
    Disjoint (reach H {x} t) (reach H {y} r) :=
  Finset.disjoint_left.mpr fun _ hu hv => h (reach_concat hu (reach_reverse hv))

end Papers.Paper01.KimLiu
