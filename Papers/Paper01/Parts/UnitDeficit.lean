module

public import Papers.Paper01.Parts.OutsideDegree
public import Papers.Shared.GraphTheory.HalfDeficit
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Papers.Paper01.Parts

open scoped Classical
open Papers.Shared.PermutationStats
open Shared.GraphCounts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε γ a : ℝ} {f : Frame G ε}
  {z x y : V} {u v : f.Node} {i : V × V}

theorem Frame.node_nonempty (f : Frame G ε) (u : f.Node) : u.val.Nonempty := by
  rcases Frame.cases u with ⟨x,_,he⟩|⟨z,_,i,_,he⟩
  · exact ⟨x,by simp [he]⟩
  exact ⟨i.1,by simp [he,ends]⟩

def Frame.rep (f : Frame G ε) (u : f.Node) := (f.node_nonempty u).choose

theorem Frame.rep_mem (f : Frame G ε) (u : f.Node) : f.rep u ∈ u.val :=
  (f.node_nonempty u).choose_spec

theorem Candidates.rep_injective (h : Candidates f γ a) (s : Scale ε γ) :
    Function.Injective f.rep := by
  intro u v he
  apply h.unique s (f.rep_mem u)
  rw [he]; exact f.rep_mem v

theorem Frame.original (ha : f.graph.Adj u v) (hv : v ∉ f.bad u) :
    u.val = {f.rep u} ∧ f.link u v := by
  have hc : u.val.card = 1 := by
    by_contra hn
    rw [Frame.bad,ite_eq_right hn] at hv
    exact hv ((f.graph.mem_neighborFinset ..).mpr ha)
  obtain ⟨x,he⟩ := Finset.card_eq_one.mp hc
  have hx := f.rep_mem u
  rw [he,Finset.mem_singleton] at hx
  rw [Frame.bad,ite_eq_left hc,Frame.mem_shared] at hv
  exact ⟨by rw [hx,he],ha.2.resolve_right hv⟩

theorem Frame.restore (ha : f.graph.Adj u v) (hv : v ∉ f.bad u)
    (he : v.val = {f.rep v}) : G.Adj (f.rep u) (f.rep v) := by
  obtain ⟨hu,x,hx,y,hy,hg⟩ := Frame.original ha hv
  rw [hu,Finset.mem_singleton] at hx
  rw [he,Finset.mem_singleton] at hy
  rwa [← hx,← hy]

theorem Candidates.max_degree (h : Candidates f γ a) (s : Scale ε γ) :
    f.graph.maxDegree ≤ G.maxDegree := by
  apply f.graph.maxDegree_le_of_forall_degree_le
  intro u
  have hu := h.closed s u
  rw [Frame.closed,width_eq] at hu
  exact Nat.cast_le.mp (le_of_add_le_add_right hu)

theorem Candidates.outside_deficit (h : Candidates f γ a) (s : Scale ε γ)
    (he : u.val = {x}) :
    (width G^2 - t G x)/2 ≤ width G^2 - t f.graph u := by
  have hx := f.rep_mem u
  rw [he,Finset.mem_singleton] at hx
  rw [← hx,← arcs_neighborhood,← arcs_neighborhood]
  apply half_deficit (bad := f.bad) (h.rep_injective s)
    ((Nat.cast_le.mpr (h.max_degree s)).trans (width_ge G))
  · intro w
    have hl := h.slack s w
    rw [Frame.closed] at hl
    linarith only [hl]
  intro w hw hwn v hv hvn hwv h₁ h₂
  have ew := (Frame.original hwv h₁).1
  have ev := (Frame.original hwv.symm h₂).1
  rw [G.mem_neighborFinset,G.mem_neighborFinset]
  exact ⟨Frame.restore ((f.graph.mem_neighborFinset ..).mp hw) hwn ew,
    Frame.restore ((f.graph.mem_neighborFinset ..).mp hv) hvn ev,Frame.restore hwv h₁ ev⟩

end Papers.Paper01.Parts
