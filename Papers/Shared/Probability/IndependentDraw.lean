module

public import Papers.Shared.Probability.StepMixture
public import Papers.Shared.Probability.FairSubset
public import Papers.Shared.GraphTheory.Neighborhood

@[expose] public section

noncomputable section

namespace Papers.Shared.Draws

open scoped Classical

open Papers.Shared.PermutationStats

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x v : V} {W S Z : Finset V} {m j h k : ℕ} {b : ℕ → ℝ} {r : ℝ}

def zone (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) := insert v (G.neighborFinset v)

theorem mem_zone : x ∈ zone G v ↔ x = v ∨ G.Adj v x := by simp [zone]

theorem zone_comm : x ∈ zone G v ↔ v ∈ zone G x := by
  rw [mem_zone,mem_zone,eq_comm, G.adj_comm]

theorem card_zone : (zone G v).card = G.degree v + 1 := by
  rw [zone,Finset.card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree]

def chosen (x : V) (w : Fin j → V) := x ∈ Finset.univ.image w

def inclusion (p : Law (Fin j → V)) (x : V) := p.prob (chosen x)

omit [Fintype V] in
theorem chosen_prepend {w : Fin j → V} :
    chosen x (prepend v w) ↔ v = x ∨ chosen x w := by
  simp only [chosen,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    revert hi
    exact Fin.cases (fun he => Or.inl he) (fun k he => Or.inr ⟨k,he⟩) i
  rintro (he|⟨i,hi⟩)
  · exact ⟨0,he⟩
  exact ⟨i.succ,hi⟩

structure Clean (G : SimpleGraph V) (W : Finset V) (w : Fin j → V) : Prop where
  mem : ∀ i, w i ∈ W
  inj : Function.Injective w
  free : ∀ i k, ¬ G.Adj (w i) (w k)

theorem Clean.cons {w : Fin j → V} (hw : Clean G S w) (hv : v ∈ W)
    (hs : S ⊆ W \ zone G v) : Clean G W (prepend v w) := by
  have hu (i) := Finset.mem_sdiff.mp (hs (hw.mem i))
  have he (i) := not_or.mp (mt mem_zone.mpr (hu i).2)
  refine ⟨Fin.cases hv (fun i => (hu i).1), Fin.cons_injective_iff.mpr
    ⟨fun ⟨i,hi⟩ => (he i).1 hi, hw.inj⟩, ?_⟩
  intro i k
  refine Fin.cases ?_ (fun a => ?_) i
  · exact Fin.cases (G.loopless.irrefl v) (fun j => (he j).2) k
  exact Fin.cases (fun hadj => (he a).2 (SimpleGraph.Adj.symm hadj)) (fun j => hw.free a j) k

structure Valid (G : SimpleGraph V) (W : Finset V) (b : ℕ → ℝ)
    (p : Law (Fin j → V)) : Prop where
  clean : ∀ w, 0 < p.mass w → Clean G W w
  cap : StepBound p id b

structure Fair (G : SimpleGraph V) (W : Finset V) (b : ℕ → ℝ) (r : ℝ)
    (p : Law (Fin j → V)) : Prop extends Valid G W b p where
  eq : ∀ x ∈ W, inclusion p x = r

omit [DecidableRel G.Adj] in
theorem Valid.outside {p : Law (Fin j → V)} (hp : Valid G W b p) (hx : x ∉ W) :
    inclusion p x = 0 := by
  apply p.prob_of_none
  intro w hw ha
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
  exact hx (hi ▸ (hp.clean w hw).mem i)

omit [DecidableRel G.Adj] in
theorem Valid.total {p : Law (Fin j → V)} (hp : Valid G W b p) :
    ∑ x ∈ W, inclusion p x = j := by
  unfold inclusion Law.prob
  rw [← p.avg_sum W (fun x w => flag (chosen x w))]
  apply Eq.trans _ (p.avg_const j)
  apply p.avg_congr
  intro w hw
  have hc := hp.clean w hw
  have hs : Finset.univ.image w ⊆ W := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hc.mem i
  rw [show ∑ x ∈ W, flag (chosen x w) = ((Finset.univ.image w).card:ℝ) from
    flag_card _ hs,Finset.card_image_of_injective _ hc.inj,Finset.card_univ,Fintype.card_fin]

omit [DecidableRel G.Adj] in
theorem Valid.mix {I : Type*} [Fintype I] {q : I → Law (Fin j → V)}
    (hq : ∀ i, Valid G W b (q i)) (p : Law I) : Valid G W b (p.mix q) := by
  refine ⟨?_,step_mix (fun i => (hq i).cap)⟩
  intro w hw
  obtain ⟨i,_,hi⟩ := Law.mix_support hw
  exact (hq i).clean w hi

end Papers.Shared.Draws
