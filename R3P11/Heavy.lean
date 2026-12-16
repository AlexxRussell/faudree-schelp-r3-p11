module

public import R3P11.RouteData
public import R3P11.Interior
public import R3P11.Depth
public import R3P11.Light

@[expose] public section

/-! A vertex with four neighbours on a longest path forces a restricted
configuration. The distance inequalities leave six cases. If the exterior
is independent, four of the path vertices can join it. Otherwise an
exterior edge leads to the stronger edge bound. -/

open SimpleGraph Finset

namespace P11.Routes

theorem classify {m a b c d : ℕ} (lo : 1 ≤ a) (ab : a+2 ≤ b) (bc : b+2 ≤ c)
    (cd : c+2 ≤ d) (hi : d+2 ≤ m) (len : m ≤ 10) : Cases m [a,b,c,d] := by
  have cases :
      (m = 9 ∧ a = 1 ∧ b = 3 ∧ c = 5 ∧ d = 7) ∨
      (m = 10 ∧ a = 1 ∧ b = 3 ∧ c = 5 ∧ d = 7) ∨
      (m = 10 ∧ a = 1 ∧ b = 3 ∧ c = 5 ∧ d = 8) ∨
      (m = 10 ∧ a = 1 ∧ b = 3 ∧ c = 6 ∧ d = 8) ∨
      (m = 10 ∧ a = 1 ∧ b = 4 ∧ c = 6 ∧ d = 8) ∨
      (m = 10 ∧ a = 2 ∧ b = 4 ∧ c = 6 ∧ d = 8) := by omega
  rcases cases with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  · exact m9_1357
  · exact m10_1357
  · exact m10_1358
  · exact m10_1368
  · exact m10_1468
  · exact m10_2468

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {p : List V}

private theorem tail_bound (h : Longest G S p) (m : p.length ≤ 10) (conn : Conn G S)
    {x : V} (hx : x ∈ S \ p.toFinset) (dx : deg G p.toFinset x = 4)
    {D : List ℕ} (hd : ∀ i ∈ D, i ∈ Longest.slots G p x)
    {T : TailData} (t : Tails p.length D T) (out : ¬Ind G (S \ p.toFinset)) :
    edges G p.toFinset + 15 ≤ 4 * p.length := by
  have pn : p.toFinset.Nonempty := card_pos.mp (by have := deg_le G p.toFinset x; omega)
  obtain ⟨y,hy,z,hz,zy,w,hw,yw⟩ := tail_contact h.inside pn conn out
  have xy : x ≠ y := by
    rintro rfl
    have := h.edge_degree m hx hz zy.symm
    omega
  have xz : x ≠ z := by
    rintro rfl
    have := h.edge_degree m hx hy zy
    omega
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
  obtain ⟨f,r⟩ := h.frame2 hx hd hy xy hz xz zy.symm (Longest.mem_slots.mpr ⟨hi,yw⟩)
  obtain ⟨u,_,_,bad|⟨count,ban⟩⟩ := t i (List.mem_range.mpr hi)
  · exact (impossible h r bad).elim
  · exact cap h r count ban

theorem heavy (conn : Conn G S) (p : List V) (h : Longest G S p) (m : p.length ≤ 10)
    (x : V) (hx : x ∈ S \ p.toFinset) (dx : deg G p.toFinset x = 4) :
    edges G p.toFinset + 9 ≤ 4 * p.length ∧
    ((∃ I ⊆ p.toFinset, Ind G (I ∪ (S \ p.toFinset)) ∧ p.length ≤ I.card + 6) ∨
      edges G p.toFinset + 15 ≤ 4 * p.length) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,lo,ab,bc,cd,hi,len⟩ := h.four_slots m hx dx
  obtain ⟨I,B,C,T,⟨count,ban⟩,ind,tail⟩ := classify lo ab bc cd hi len
  let D := [a,b,c,d]
  have sub : ∀ i ∈ D, i ∈ Longest.slots G p x := by
    simp only [D,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨ha,hb,hc,hd⟩
  have eq : D.toFinset = Longest.slots G p x := by
    apply eq_of_subset_of_card_le (fun i e => sub i (List.mem_toFinset.mp e))
    have nd : D.Nodup := by simp [D]; omega
    rw [h.slots_card,dx,List.toFinset_card_of_nodup nd]
    exact le_rfl
  obtain ⟨f,r,_⟩ := h.frame0 hx sub
  refine ⟨cap h r count ban,?_⟩
  by_cases out : Ind G (S \ p.toFinset)
  · have exactD (i : ℕ) : i ∈ D ↔ i ∈ Longest.slots G p x := by
      rw [←eq,List.mem_toFinset]
    exact .inl (interior h hx exactD ban ind out)
  · exact .inr (tail_bound h m conn hx dx sub tail out)

end P11.Routes
