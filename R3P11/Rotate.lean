module

public import R3P11.HostBase

@[expose] public section

/-! Spanning paths and rotations at their endpoints. -/

namespace P11

variable {V : Type} [DecidableEq V]

/-- A simple path from `x` to `y` using exactly the vertices in `P`. -/
def Span (G : SimpleGraph V) (P : Finset V) (x y : V) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.toFinset = P ∧ l.head? = some x ∧
    l.getLast? = some y

namespace Span

variable {G : SimpleGraph V} {P : Finset V} {x y : V}

omit [DecidableEq V] in
private theorem reverse {l : List V} (ch : l.IsChain G.Adj) : l.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)

theorem symm (h : Span G P x y) : Span G P y x := by
  obtain ⟨l,nd,ch,hp,hx,hy⟩ := h
  refine ⟨l.reverse,List.nodup_reverse.mpr nd,reverse ch,?_,?_,?_⟩
  · rw [List.toFinset_reverse,hp]
  · rw [List.head?_reverse,hy]
  · rw [List.getLast?_reverse,hx]

theorem left (h : Span G P x y) : x ∈ P := by
  obtain ⟨l,_,_,rfl,hx,_⟩ := h
  exact List.mem_toFinset.mpr (List.mem_of_mem_head? hx)

theorem right (h : Span G P x y) : y ∈ P := h.symm.left

theorem ne (h : Span G P x y) (hp : 2 ≤ P.card) : x ≠ y := by
  obtain ⟨l,nd,_,rfl,hx,hy⟩ := h
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hx
  rw [List.toFinset_card_of_nodup nd] at hp
  cases t with
  | nil => simp at hp
  | cons z t =>
    have hy' : (z::t).getLast? = some y := hy
    intro e
    subst y
    exact (List.nodup_cons.mp nd).1 (List.mem_of_mem_getLast? hy')

/-- Reverse the portion ending just before a neighbor of `x`. -/
private theorem rotate {l : List V} (nd : l.Nodup) (ch : l.IsChain G.Adj)
    (hp : l.toFinset = P) (hx : l.head? = some x) (hy : l.getLast? = some y)
    {u v : V} (cut : List.IsInfix [u,v] l) (e : G.Adj x v) : Span G P y u := by
  obtain ⟨s,t,eqn⟩ := cut
  let a := s ++ [u]
  let b := v :: t
  have eq : l = a ++ b := by rw [← eqn]; simp [a,b]
  have na : a ≠ [] := by simp [a]
  have nb : b ≠ [] := by simp [b]
  rw [eq] at nd ch hp hx hy
  rw [List.head?_append_of_ne_nil a na] at hx
  rw [List.getLast?_append_of_ne_nil a nb] at hy
  apply symm
  refine ⟨a.reverse ++ b, ((List.reverse_perm a).append_right b).nodup_iff.mpr nd,
    (reverse ch.left_of_append).append ch.right_of_append ?_,?_,?_,?_⟩
  · simp [List.getLast?_reverse,hx,b,e]
  · simpa only [List.toFinset_append,List.toFinset_reverse] using hp
  · rw [List.head?_append_of_ne_nil _ (by simpa using na),List.head?_reverse]
    exact List.getLast?_eq_some_iff.mpr ⟨s,rfl⟩
  · rw [List.getLast?_append_of_ne_nil _ nb,hy]

omit [DecidableEq V] in
/-- Count marked vertices after the first one by counting their predecessors. -/
private theorem count_predecessors {R S : V → Prop} [DecidablePred R] [DecidablePred S]
    (l : List V) (ch : l.IsChain (fun u v => R v → S u)) :
    (l.tail.filter (fun v => decide (R v))).length ≤
      (l.filter (fun u => decide (S u))).length := by
  induction l with
  | nil => simp
  | cons u l ih =>
    cases l with
    | nil => simp
    | cons v l =>
      obtain ⟨step,rest⟩ := List.isChain_cons_cons.mp ch
      specialize ih rest
      simp only [List.tail_cons] at ih ⊢
      rw [List.filter_cons, List.filter_cons (x := u)]
      simp only [decide_eq_true_eq]
      split <;> split
      · exact Nat.succ_le_succ ih
      · exact absurd (step ‹R v›) ‹¬S u›
      · exact Nat.le_succ_of_le ih
      · exact ih

/-- Every neighbor of the first endpoint has a distinct predecessor
that can serve as the other endpoint of a spanning path from `y`. -/
theorem degree_le [DecidableRel G.Adj] [DecidablePred (Span G P y)] (h : Span G P x y) :
    (P.filter (G.Adj x)).card ≤ (P.filter (Span G P y)).card := by
  obtain ⟨l,nd,ch,hp,hx,hy⟩ := h
  have chain : l.IsChain (fun u v => G.Adj x v → Span G P y u) :=
    (List.isChain_isInfix l).imp fun _ _ cut => rotate nd ch hp hx hy cut
  have shift := count_predecessors l chain
  have same : l.filter (fun v => decide (G.Adj x v)) =
      l.tail.filter (fun v => decide (G.Adj x v)) := by
    obtain ⟨s,eq⟩ := List.head?_eq_some_iff.mp hx
    simp [eq]
  have bound : (l.toFinset.filter (G.Adj x)).card ≤
      (l.toFinset.filter (Span G P y)).card := by
    rw [List.filter_toFinset, List.filter_toFinset, List.toFinset_card_of_nodup (nd.filter _),
      List.toFinset_card_of_nodup (nd.filter _), same]
    exact shift
  rwa [hp] at bound

/-- A spanning path whose endpoints are adjacent can be started anywhere. -/
theorem cycle (h : Span G P x y) (edge : G.Adj x y) (z : V) (hz : z ∈ P) :
    ∃ w, Span G P z w := by
  obtain ⟨l,nd,ch,hp,hx,hy⟩ := h
  rw [← hp] at hz
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hz)
  by_cases hs : s = []
  · subst s
    exact ⟨y,z::t,nd,ch,hp,rfl,hy⟩
  rw [List.head?_append_of_ne_nil _ hs] at hx
  rw [List.getLast?_append_cons] at hy
  refine ⟨s.getLast hs,(z :: t) ++ s,List.nodup_append_comm.mp nd,
    ch.right_of_append.append ch.left_of_append ?_,?_,rfl,?_⟩
  · simp [hx,hy,edge.symm]
  · rw [List.toFinset_append, Finset.union_comm, ← List.toFinset_append, hp]
  · rw [List.getLast?_append_of_ne_nil _ hs, List.getLast?_eq_some_getLast hs]

end Span
end P11
