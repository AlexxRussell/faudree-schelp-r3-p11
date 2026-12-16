module

public import R3P11.Light
public import R3P11.OuterCost
public import R3P11.Bridge

@[expose] public section

namespace P11
open Finset

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem choose_path (G : SimpleGraph V) (S : Finset V) (ne : S.Nonempty)
    (free : ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ 10) :
    ∃ p, Longest G S p ∧ p ≠ [] := by
  classical
  let sizes := (range 11).filter (fun n => ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧
    (∀ y ∈ l, y ∈ S) ∧ l.length = n)
  obtain ⟨u,hu⟩ := ne
  have one : 1 ∈ sizes := mem_filter.mpr
    ⟨mem_range.mpr (by decide),[u],by simp,.singleton _,by simpa using hu,rfl⟩
  have has : sizes.Nonempty := ⟨1,one⟩
  obtain ⟨p,nd,ch,sub,len⟩ := (mem_filter.mp (max'_mem sizes has)).2
  refine ⟨p,⟨nd,ch,sub,?_⟩,?_⟩
  · intro l nl cl sl
    rw [len]
    exact le_max' sizes _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (free l nl cl)), l,nl,cl,sl,rfl⟩)
  · have pos := le_max' sizes 1 one
    intro empty
    simp [empty] at len
    omega

private theorem limits : ∀ n : Fin 22, 13 ≤ n.val →
    let t := (21 - n.val) * (20 - n.val) / 2
    3 * n.val + 2 + t < 70 ∧ 4 * n.val + t < 85 ∧
    (79 ≤ 4 * n.val + t → n.val = 13 ∨ n.val = 20 ∨ n.val = 21) := by
  decide +kernel

/-- A large component carrying enough of the densest color must have an
independent set omitting at most six of its vertices. -/
theorem connected (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (free : ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ 10)
    (conn : Conn G S) (hn : 13 ≤ S.card) (hu : S.card ≤ 21)
    (dense : 70 ≤ edges G S + (21 - S.card) * (20 - S.card) / 2)
    (heavy : ∀ (p : List V), Longest G S p → p.length ≤ 10 →
      ∀ x ∈ S \ p.toFinset, deg G p.toFinset x = 4 →
        edges G p.toFinset + 9 ≤ 4 * p.length ∧
        ((∃ I ⊆ p.toFinset, Ind G (I ∪ (S \ p.toFinset)) ∧ p.length ≤ I.card + 6) ∨
          edges G p.toFinset + 15 ≤ 4 * p.length)) :
    (S.card = 13 ∨ S.card = 20 ∨ S.card = 21) ∧
      ∃ I ⊆ S, Ind G I ∧ S.card ≤ I.card + 6 := by
  obtain ⟨p,h,pn⟩ := choose_path G S (card_pos.mp (by omega)) free
  have m := free p h.nd h.ch
  have lim := limits ⟨S.card,by omega⟩ hn
  dsimp only at lim
  obtain ⟨low, gap, allowed⟩ := lim
  by_cases cap : ∀ x ∈ S \ p.toFinset, deg G p.toFinset x ≤ 3
  · have light := light_bound h hn m conn cap (h.cost m pn conn le_rfl cap)
    omega
  push Not at cap
  obtain ⟨x,hx,large⟩ := cap
  have four : deg G p.toFinset x = 4 := by
    have := h.single m hx
    omega
  have outside := h.cost m pn conn (show 3 ≤ 4 by decide) (fun _ hy => h.single m hy)
  have split := split_sub G h.inside
  have card := card_sdiff_add_card_eq_card h.inside
  rw [List.toFinset_card_of_nodup h.nd] at card
  obtain ⟨bound,alt⟩ := heavy p h m x hx four
  refine ⟨allowed (by omega),?_⟩
  rcases alt with ⟨I,sub,ind,size⟩ | small
  · refine ⟨I ∪ (S \ p.toFinset), union_subset (sub.trans h.inside) sdiff_subset, ind,?_⟩
    rw [card_union_of_disjoint (disjoint_sdiff.mono_left sub)]
    omega
  · omega

end P11
