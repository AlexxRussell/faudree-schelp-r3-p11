module

public import R3P11.Frame
public import R3P11.Routes

@[expose] public section

/-! Lift an independent set of path indices through the frame. For an
exterior vertex distinct from the specified star center, extend the
indexing by one vertex and use the second family of forbidden routes. -/

namespace P11.Routes
open Finset

theorem interior {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {p : List V} (h : Longest G S p) {x : V} (hx : x ∈ S \ p.toFinset)
    {D : List ℕ} (exactD : ∀ i, i ∈ D ↔ i ∈ Longest.slots G p x) {I : List ℕ} {B C : Block}
    (ban : Bans p.length (p.length+1) D [] B) (ind : Independent p.length D I B C)
    (out : Ind G (S \ p.toFinset)) :
    ∃ J ⊆ p.toFinset, Ind G (J ∪ (S \ p.toFinset)) ∧ p.length ≤ J.card + 6 := by
  have hd : ∀ i ∈ D, i ∈ Longest.slots G p x := fun i => (exactD i).mp
  obtain ⟨f,r,_⟩ := h.frame0 hx hd
  obtain ⟨nd,size,info,other⟩ := ind
  let J := I.toFinset.image f
  have sub : I.toFinset ⊆ range p.length := fun i hi =>
    mem_range.mpr (info i (List.mem_toFinset.mp hi)).1
  have inj : Set.InjOn f ↑I.toFinset :=
    fun _ hi _ hj => r.inj ((mem_range.mp (sub hi)).trans_le r.len)
      ((mem_range.mp (sub hj)).trans_le r.len)
  have card : J.card = I.length := by
    rw [show J = I.toFinset.image f from rfl,card_image_iff.mpr inj,List.toFinset_card_of_nodup nd]
  have within : Ind G J := by
    intro a ha b hb e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have ne : i ≠ j := fun eq => e.ne (congrArg f eq)
    exact missing h r ban ((info i (List.mem_toFinset.mp hi)).2.2.2 j
      (List.mem_toFinset.mp hj) ne) e
  have across : ∀ a ∈ J, ∀ y ∈ S \ p.toFinset, ¬ G.Adj a y := by
    intro a ha y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨lt,notD,away,_⟩ := info i (List.mem_toFinset.mp hi)
    rw [r.base i lt] at e
    by_cases ne : x = y
    · subst y
      exact notD ((exactD i).mpr (Longest.mem_slots.mpr ⟨lt,e.symm⟩))
    obtain ⟨g,s,_,gy⟩ := h.frame1 hx hd hy ne
    exact missing h s other away (by rw [s.base i lt,gy]; exact e)
  refine ⟨J,?_,?_,by rw [card]; exact size⟩
  · rw [← r.image]
    exact image_mono f sub
  · intro a ha b hb e
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact within a ha b hb e
    · exact across a ha b hb e
    · exact across b hb a ha e.symm
    · exact out a ha b hb e

end P11.Routes
