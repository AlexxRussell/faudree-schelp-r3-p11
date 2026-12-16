module

public import R3P11.OuterBase
public import R3P11.EndCut
public import R3P11.Slots

@[expose] public section

/-! An edge estimate for a longest path with sparse exterior attachments. -/

namespace P11

open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {p : List V}

namespace Longest

theorem span (h : Longest G S p) (hn : S.Nonempty) : ∃ x y, Span G p.toFinset x y := by
  obtain ⟨x,hx⟩ := hn
  have size := h.best [x] (by simp) (.singleton _) (by simpa using hx)
  have ne : p ≠ [] := by intro e; simp [e] at size
  exact ⟨p.head ne,p.getLast ne,p,h.nd,h.ch,rfl,List.head?_eq_some_head ne,
    List.getLast?_eq_some_getLast ne⟩

/-- An exterior path cannot join an endpoint of a path that misses fewer
vertices of the longest path than the exterior path would add. -/
theorem no_tail (h : Longest G S p) {Q : Finset V} (sub : Q ⊆ p.toFinset)
    {l : List V} (nd : l.Nodup) (ch : l.IsChain G.Adj)
    (out : ∀ v ∈ l, v ∈ S \ p.toFinset) {v x : V} (last : l.getLast? = some v)
    (edge : G.Adj v x) (long : p.length < l.length + Q.card) (y : V) :
    ¬Span G Q x y := by
  rintro ⟨q,nq,cq,rfl,hx,_⟩
  have disj : l.Disjoint q := List.disjoint_left.mpr fun u hu hq =>
    (mem_sdiff.mp (out _ hu)).2 (sub (List.mem_toFinset.mpr hq))
  have chain := ch.append cq (by simp [last,hx,edge])
  have bound := h.best _ (nd.append nq disj) chain (by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact (mem_sdiff.mp (out u hu)).1
    · exact h.inside (sub (List.mem_toFinset.mpr hu)))
  rw [List.toFinset_card_of_nodup nq] at long
  rw [List.length_append] at bound
  exact long.not_ge bound

end Longest

/-- If the exterior contains an edge, a nontrivial exterior component
meets the path. Take the cut of all nonisolated exterior vertices. -/
theorem tail_contact {P : Finset V} (ps : P ⊆ S) (pn : P.Nonempty)
    (conn : Conn G S) (e : ¬Ind G (S \ P)) :
    ∃ u ∈ S \ P, ∃ v ∈ S \ P, G.Adj v u ∧ ∃ x ∈ P, G.Adj u x := by
  classical
  let X := S \ P
  let T := X.filter fun u => ∃ v ∈ X, G.Adj v u
  have ts : T ⊆ S := (filter_subset _ _).trans sdiff_subset
  have tn : T.Nonempty := by
    unfold Ind at e
    push Not at e
    obtain ⟨v,hv,u,hu,vu⟩ := e
    exact ⟨u,mem_filter.mpr ⟨hu,v,hv,vu⟩⟩
  have proper : T ≠ S := by
    obtain ⟨x,hx⟩ := pn
    intro eq
    have tx : x ∈ T := eq.symm ▸ ps hx
    exact (mem_sdiff.mp (mem_filter.mp tx).1).2 hx
  obtain ⟨u,hu,x,hx,ux⟩ := conn T ts tn proper
  obtain ⟨ou,v,ov,vu⟩ := mem_filter.mp hu
  have xp : x ∈ P := by
    obtain ⟨xs,xt⟩ := mem_sdiff.mp hx
    by_contra nx
    exact xt (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xs,nx⟩,u,ou,ux⟩)
  exact ⟨u,ou,v,ov,vu,x,xp,ux⟩

/-- With the exterior contribution bounded by three edges per vertex,
the path contributes at most two further edges above the same rate. -/
theorem light_bound [DecidableRel G.Adj] (h : Longest G S p) (hn : 13 ≤ S.card)
    (m : p.length ≤ 10) (conn : Conn G S)
    (hd : ∀ x ∈ S \ p.toFinset, deg G p.toFinset x ≤ 3)
    (cost : edges G (S \ p.toFinset) + crossEdges G (S \ p.toFinset) p.toFinset
      ≤ 3 * (S \ p.toFinset).card) : edges G S ≤ 3 * S.card + 2 := by
  classical
  let P := p.toFinset
  let X := S \ P
  let D := P.filter fun u => ∃ x ∈ X, G.Adj x u
  have ps : P ⊆ S := h.inside
  have plen : P.card = p.length := List.toFinset_card_of_nodup h.nd
  have path : ∃ u v, Span G P u v := h.span (card_pos.mp (by omega))
  have pn : P.Nonempty := by
    obtain ⟨u,v,uv⟩ := path
    exact ⟨u,uv.left⟩
  have neq : P ≠ S := by intro e; rw [e] at plen; omega
  have dn : D.Nonempty := by
    obtain ⟨u,hu,v,hv,uv⟩ := conn P ps pn neq
    exact ⟨u,mem_filter.mpr ⟨hu,v,hv,uv.symm⟩⟩
  have blocked : ∀ u ∈ D, ∀ y, ¬Span G P u y := by
    intro u hu
    obtain ⟨_,x,hx,xu⟩ := mem_filter.mp hu
    exact h.no_tail (l := [x]) (Subset.refl P) (by simp) (.singleton _)
      (by simpa [X,P] using hx) rfl xu (by change p.length < 1 + P.card; omega)
  have bounds := endpoint_bounds path (by omega) D (filter_subset _ _) dn blocked
  have size : X.card + P.card = S.card := card_sdiff_add_card_eq_card ps
  change edges G X + crossEdges G X P ≤ 3 * X.card at cost
  rw [split_sub G ps]
  change edges G P + edges G X + crossEdges G X P ≤ _
  by_cases short : P.card ≤ 9
  · have b := bounds.1 short
    omega
  have ten : P.card = 10 := by omega
  by_cases ind : Ind G X
  · have zero := no_edges G ind
    have cut : crossEdges G X P ≤ X.card * min D.card 3 := by
      apply cut_bound
      intro x hx
      refine le_min (card_le_card ?_) (hd x hx)
      intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1,x,hx,(mem_filter.mp hu).2⟩
    by_cases many : 3 ≤ D.card
    · have b := bounds.2.2.2.2.1 ten many
      omega
    by_cases pair : 2 ≤ D.card
    · have b := bounds.2.2.2.1 ten pair
      rw [show min D.card 3 = 2 by omega] at cut
      omega
    have b := bounds.2.2.1 ten
    have pos := card_pos.mpr dn
    rw [show min D.card 3 = 1 by omega] at cut
    omega
  · obtain ⟨u,hu,v,hv,vu,x,hx,ux⟩ := tail_contact ps pn conn ind
    have b : edges G P ≤ 32 := by
      refine endpoint_cut path ten hx (blocked x (mem_filter.mpr ⟨hx,u,hu,ux⟩)) ?_
      intro z hz _
      apply h.no_tail (l := [v,u]) (erase_subset z P) (by simp [vu.ne])
        (List.isChain_pair.mpr vu) (by simpa [P] using And.intro hv hu) rfl ux
      rw [card_erase_of_mem hz]
      change p.length < 2 + (P.card - 1)
      omega
    omega

end P11
