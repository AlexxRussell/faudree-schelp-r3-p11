module

public import R3P11.Depth
public import R3P11.Outer

@[expose] public section

namespace P11.Longest
open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {p : List V}

/-- Charge each nontrivial exterior component three edges per vertex.
Isolated vertices are charged only for their neighbors on the path. -/
theorem cost (h : Longest G S p) (m : p.length ≤ 10) (pn : p ≠ []) (conn : Conn G S)
    {k : ℕ} (hk : 3 ≤ k) (cap : ∀ x ∈ S \ p.toFinset, deg G p.toFinset x ≤ k) :
    edges G (S \ p.toFinset) + crossEdges G (S \ p.toFinset) p.toFinset ≤
      k * (S \ p.toFinset).card := by
  apply piece_bound
  intro R sub nr rc sep
  by_cases size : 2 ≤ R.card
  swap
  · have ind : Ind G R := by
      intro u hu v hv uv
      exact uv.ne (card_le_one.mp (by omega) u hu v hv)
    rw [no_edges G ind, zero_add, Nat.mul_comm]
    exact cut_bound G (fun u hu => cap _ (sub hu))
  have rs : R ⊆ S := sub.trans sdiff_subset
  have dis : Disjoint R p.toFinset := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (sub hx)).2
  have proper : R ≠ S := by
    obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil pn
    have mem : x ∈ (x::t).toFinset := by simp
    intro eq
    exact disjoint_left.mp dis (eq.symm ▸ h.inside mem) mem
  obtain ⟨u,hu,v,hv,e⟩ := conn R rs nr proper
  have vp : v ∈ p.toFinset := by
    by_contra vn
    obtain ⟨vs,vr⟩ := mem_sdiff.mp hv
    exact sep u hu v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨vs,vn⟩,vr⟩) e
  refine le_trans (outer_bound G p.toFinset R rc size ⟨u,hu,v,vp,e⟩ dis ?_ ?_)
    (Nat.mul_le_mul_right _ hk)
  · intro x l nd ch incl
    exact h.depth m x l nd ch (fun y hy => sub (incl y hy))
  · intro x hx y hy xy
    exact h.pair m (sub hx) (sub hy) xy

end P11.Longest
