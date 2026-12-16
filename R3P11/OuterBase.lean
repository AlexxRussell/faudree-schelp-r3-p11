module

public import R3P11.Counts

@[expose] public section

namespace P11
open Finset

variable {V : Type} [DecidableEq V]

/-- Connectedness of the graph induced on a finite set, expressed by its cuts. -/
def Conn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ A ⊆ S, A.Nonempty → A ≠ S → ∃ x ∈ A, ∃ y ∈ S \ A, G.Adj x y

/-- Choose the smallest subset closed under taking neighbors in S. -/
theorem conn_piece (G : SimpleGraph V) {S : Finset V} {x : V} (hx : x ∈ S) :
    ∃ R ⊆ S, x ∈ R ∧ Conn G R ∧ ∀ u ∈ R, ∀ v ∈ S \ R, ¬G.Adj u v := by
  classical
  let closed (R : Finset V) := ∀ u ∈ R, ∀ v ∈ S, G.Adj u v → v ∈ R
  let pieces := S.powerset.filter (fun R => x ∈ R ∧ closed R)
  have has : S ∈ pieces := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _), hx, fun _ _ _ hv _ => hv⟩
  obtain ⟨R, hR, least⟩ := exists_min_image pieces Finset.card ⟨S,has⟩
  obtain ⟨sub, xr, clo⟩ := mem_filter.mp hR
  have rs := mem_powerset.mp sub
  refine ⟨R, rs, xr, ?_, ?_⟩
  · intro A ar ne proper
    by_contra! cut
    by_cases xa : x ∈ A
    · have ha : A ∈ pieces := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (ar.trans rs), xa, ?_⟩
        intro u hu v hv e
        by_contra vn
        exact cut u hu v (mem_sdiff.mpr ⟨clo u (ar hu) v hv e, vn⟩) e
      exact proper (eq_of_subset_of_card_le ar (least _ ha))
    · have ha : R \ A ∈ pieces := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans rs),
          mem_sdiff.mpr ⟨xr,xa⟩, ?_⟩
        intro u hu v hv e
        exact mem_sdiff.mpr ⟨clo u (mem_sdiff.mp hu).1 v hv e, fun va => cut v va u hu e.symm⟩
      have := least _ ha
      have := card_sdiff_add_card_eq_card ar
      have := card_pos.mpr ne
      omega
  · intro u hu v hv e
    exact (mem_sdiff.mp hv).2 (clo u hu v (mem_sdiff.mp hv).1 e)

/-- Sum an edge estimate over the connected components of S. -/
theorem piece_bound (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V) (k : ℕ)
    (h : ∀ R ⊆ S, R.Nonempty → Conn G R → (∀ u ∈ R, ∀ v ∈ S \ R, ¬G.Adj u v) →
      edges G R + crossEdges G R P ≤ k * R.card) :
    edges G S + crossEdges G S P ≤ k * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp [edges,orderedEdgesIn,crossEdges]
  obtain ⟨R, sub, xr, con, cut⟩ := conn_piece G hx
  have localBound := h R sub ⟨x,xr⟩ con cut
  have cut0 : crossEdges G R (S \ R) = 0 := by
    unfold crossEdges
    rw [card_eq_zero,filter_eq_empty_iff]
    intro p hp
    exact cut _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
  have ss : S \ R ⊂ S := ⟨sdiff_subset, fun rev => (mem_sdiff.mp (rev hx)).2 xr⟩
  have rest := ih _ ss (by
    intro A ar ne ac cl
    refine h A (ar.trans sdiff_subset) ne ac ?_
    intro u hu v hv e
    by_cases vr : v ∈ R
    · exact cut v vr u (ar hu) e.symm
    · exact cl u hu v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,vr⟩,
        (mem_sdiff.mp hv).2⟩) e)
  have ed := split_edges G (disjoint_sdiff : Disjoint R (S \ R))
  have cr := crossEdges_union_left G (T := P) (disjoint_sdiff : Disjoint R (S \ R))
  have cnt := card_sdiff_add_card_eq_card sub
  rw [union_sdiff_of_subset sub] at ed cr
  rw [ed, cr, ← cnt, Nat.mul_add]
  omega

end P11
