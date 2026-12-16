module

public import R3P11.Counts
public import Mathlib.Data.Finset.Sort

@[expose] public section

open SimpleGraph Finset

namespace P11

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {p : List V}

/-- A longest path in the induced subgraph on S. -/
structure Longest (G : SimpleGraph V) (S : Finset V) (p : List V) : Prop where
  nd : p.Nodup
  ch : p.IsChain G.Adj
  sub : ∀ x ∈ p, x ∈ S
  best : ∀ l : List V, l.Nodup → l.IsChain G.Adj → (∀ x ∈ l, x ∈ S) → l.length ≤ p.length

namespace Longest

theorem inside (h : Longest G S p) : p.toFinset ⊆ S :=
  fun _ hx => h.sub _ (List.mem_toFinset.mp hx)

omit [DecidableEq V] in
private theorem last_take {i : ℕ} (hi : i < p.length) :
    (p.take (i+1)).getLast? = some p[i] := by
  simp [List.getLast?_take, List.getElem?_eq_getElem hi]

omit [DecidableEq V] in
private theorem first_drop {i : ℕ} (hi : i < p.length) :
    (p.drop i).head? = some p[i] := by
  rw [List.head?_drop, List.getElem?_eq_getElem hi]

omit [DecidableEq V] in
private theorem join {a b : List V} (ha : a.IsChain G.Adj) (hb : b.IsChain G.Adj)
    {x y : V} (hx : a.getLast? = some x) (hy : b.head? = some y)
    (e : G.Adj x y) : (a ++ b).IsChain G.Adj := by
  apply ha.append hb
  simpa only [hx,hy,Option.mem_def,Option.some.injEq,forall_eq'] using
    (show ∀ z, some x = some z → ∀ w, some y = some w → G.Adj z w by simp [e])

theorem margin (h : Longest G S p) {x : V} {l : List V}
    (nd : (x::l).Nodup) (ch : (x::l).IsChain G.Adj)
    (sub : ∀ y ∈ x::l, y ∈ S \ p.toFinset)
    {i : ℕ} (hi : i < p.length) (a : G.Adj x p[i]) :
    l.length + 1 ≤ i ∧ i + l.length + 2 ≤ p.length := by
  have ds : (x::l).Disjoint p := List.disjoint_left.mpr fun y hy hy' =>
    (mem_sdiff.mp (sub y hy)).2 (List.mem_toFinset.mpr hy')
  have left := h.best ((x::l).reverse ++ p.drop i)
    ((List.nodup_reverse.mpr nd).append h.nd.drop (by
      rw [List.disjoint_left]
      intro y hy hy'
      exact List.disjoint_left.mp ds (List.mem_reverse.mp hy) (List.mem_of_mem_drop hy')))
    (join (List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)) (h.ch.drop _)
      (by rw [List.getLast?_reverse]; rfl) (first_drop hi) a)
    (by
      intro y hy
      rcases List.mem_append.mp hy with b|b
      · exact (mem_sdiff.mp (sub y (List.mem_reverse.mp b))).1
      · exact h.sub y (List.mem_of_mem_drop b))
  have right := h.best (p.take (i+1) ++ x::l)
    (List.Nodup.append h.nd.take nd (by
      rw [List.disjoint_left]
      intro y hy hy'
      exact List.disjoint_left.mp ds hy' (List.mem_of_mem_take hy)))
    (join (h.ch.take _) ch (last_take hi) rfl a.symm)
    (by
      intro y hy
      rcases List.mem_append.mp hy with b|b
      · exact h.sub y (List.mem_of_mem_take b)
      · exact (mem_sdiff.mp (sub y b)).1)
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_take,
    List.length_drop] at left right
  omega

theorem gap (h : Longest G S p) {x y : V} {l : List V}
    (nd : (x::l).Nodup) (ch : (x::l).IsChain G.Adj)
    (sub : ∀ z ∈ x::l, z ∈ S \ p.toFinset) (last : (x::l).getLast? = some y)
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
    (a : G.Adj x p[i]) (b : G.Adj y p[j]) (lt : i < j) :
    i + l.length + 2 ≤ j := by
  have ds : (x::l).Disjoint p := List.disjoint_left.mpr fun z hz hz' =>
    (mem_sdiff.mp (sub z hz)).2 (List.mem_toFinset.mpr hz')
  have n : ((p.take (i+1) ++ x::l) ++ p.drop j).Nodup := by
    refine List.Nodup.append ?_ h.nd.drop ?_
    · exact List.Nodup.append h.nd.take nd (List.disjoint_left.mpr fun z hz hz' =>
        List.disjoint_left.mp ds hz' (List.mem_of_mem_take hz))
    rw [List.disjoint_left]
    intro z hz hz'
    rcases List.mem_append.mp hz with u|u
    · obtain ⟨r,hr,er⟩ := List.mem_iff_getElem.mp u
      obtain ⟨s,hs,es⟩ := List.mem_iff_getElem.mp hz'
      rw [List.getElem_take] at er
      rw [List.getElem_drop] at es
      have := h.nd.getElem_inj_iff.mp (er.trans es.symm)
      rw [List.length_take] at hr
      omega
    · exact List.disjoint_left.mp ds u (List.mem_of_mem_drop hz')
  have ne : x::l ≠ [] := by simp
  have plen := h.best _ n
    (join (join (h.ch.take _) ch (last_take hi) rfl a.symm) (h.ch.drop _)
      (by rw [List.getLast?_append_of_ne_nil _ ne, last]) (first_drop hj) b)
    (by
      intro z hz
      rcases List.mem_append.mp hz with u|u
      · rcases List.mem_append.mp u with v|v
        · exact h.sub _ (List.mem_of_mem_take v)
        · exact (mem_sdiff.mp (sub _ v)).1
      · exact h.sub _ (List.mem_of_mem_drop u))
  simp only [List.length_append, List.length_cons, List.length_drop, List.length_take] at plen
  omega

variable [DecidableRel G.Adj]

def slots (G : SimpleGraph V) [DecidableRel G.Adj] (p : List V) (x : V) :=
  (range p.length).filter (fun i => G.Adj x (p.getD i x))

omit [DecidableEq V] in
theorem mem_slots {x : V} {i : ℕ} :
    i ∈ slots G p x ↔ ∃ hi : i < p.length, G.Adj x p[i] := by
  rw [slots, mem_filter, mem_range]
  constructor
  · rintro ⟨hi,h⟩
    exact ⟨hi, by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using h⟩
  · rintro ⟨hi,h⟩
    exact ⟨hi, by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using h⟩

theorem slots_card (h : Longest G S p) (x : V) : (slots G p x).card = deg G p.toFinset x := by
  apply card_bij (fun i hi => p[i]'(mem_slots.mp hi).choose)
  · intro i hi
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), (mem_slots.mp hi).choose_spec⟩
  · exact fun _ _ _ _ e => h.nd.getElem_inj_iff.mp e
  · intro y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
    exact ⟨i,mem_slots.mpr ⟨hi,ha⟩,rfl⟩

theorem separated (h : Longest G S p) {x : V} (hx : x ∈ S \ p.toFinset)
    {i j : ℕ} (a : i ∈ slots G p x) (b : j ∈ slots G p x) (lt : i < j) :
    i + 2 ≤ j := by
  obtain ⟨hi,ai⟩ := mem_slots.mp a
  obtain ⟨hj,aj⟩ := mem_slots.mp b
  exact h.gap (l := []) (by simp) (by simp) (by simpa using hx) rfl hi hj ai aj lt

end Longest
end P11
