module

public import R3P11.Slots

@[expose] public section

open SimpleGraph Finset

namespace P11.Longest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {p : List V}

theorem depth (h : Longest G S p) (m : p.length ≤ 10) (x : V) (l : List V)
    (nd : (x::l).Nodup) (ch : (x::l).IsChain G.Adj)
    (sub : ∀ y ∈ x::l, y ∈ S \ p.toFinset)
    (pos : 0 < deg G p.toFinset x) :
    deg G p.toFinset x + l.length ≤ 4 := by
  rw [← h.slots_card] at pos ⊢
  let D := slots G p x
  have b {i} (a : i ∈ D) : l.length + 1 ≤ i ∧ i + l.length + 2 ≤ p.length := by
    obtain ⟨hi,e⟩ := mem_slots.mp a
    exact h.margin nd ch sub hi e
  have sep : Disjoint D (D.image Nat.succ) := by
    apply Finset.disjoint_left.mpr
    intro i ai bi
    obtain ⟨j,aj,rfl⟩ := mem_image.mp bi
    have := h.separated (sub x List.mem_cons_self) aj ai (Nat.lt_succ_self j)
    omega
  have ds : D ∪ D.image Nat.succ ⊆ Ico (l.length+1) (p.length-l.length) := by
    intro i hi
    rw [mem_Ico]
    rcases mem_union.mp hi with a|a
    · have := b a
      omega
    · obtain ⟨j,aj,rfl⟩ := mem_image.mp a
      have := b aj
      omega
  have z := card_le_card ds
  rw [card_union_of_disjoint sep,card_image_of_injective _ Nat.succ_injective,Nat.card_Ico] at z
  change D.card + l.length ≤ 4
  change 0 < D.card at pos
  omega

theorem single (h : Longest G S p) (m : p.length ≤ 10) {x : V}
    (hx : x ∈ S \ p.toFinset) : deg G p.toFinset x ≤ 4 := by
  by_cases pos : 0 < deg G p.toFinset x
  · exact h.depth m x [] (by simp) (by simp) (by simpa using hx) pos
  · omega

private theorem double_three (h : Longest G S p) (m : p.length ≤ 10) {x y : V}
    (hx : x ∈ S \ p.toFinset) (hy : y ∈ S \ p.toFinset) (e : G.Adj x y)
    (dx : deg G p.toFinset x = 3) :
    ∃ a b c, a ∈ slots G p x ∧ b ∈ slots G p x ∧ c ∈ slots G p x ∧
      2 ≤ a ∧ a + 2 ≤ b ∧ b + 2 ≤ c ∧ c ≤ 7 := by
  rw [← h.slots_card] at dx
  let f := (slots G p x).orderEmbOfFin dx
  have mem (i : Fin 3) : f i ∈ slots G p x := orderEmbOfFin_mem _ _ i
  have bd (i : Fin 3) : 2 ≤ f i ∧ f i ≤ 7 := by
    obtain ⟨hi,a⟩ := mem_slots.mp (mem i)
    have b := h.margin (l := [y]) (by simp [e.ne]) (by simp [e]) (by simpa using And.intro hx hy) hi a
    simp only [List.length_cons,List.length_nil] at b
    omega
  exact ⟨f 0,f 1,f 2,mem _,mem _,mem _,(bd _).1,
    h.separated hx (mem _) (mem _) (f.strictMono (by decide)),
    h.separated hx (mem _) (mem _) (f.strictMono (by decide)),(bd _).2⟩

private theorem cross_gap (h : Longest G S p) {x y : V}
    (hx : x ∈ S \ p.toFinset) (hy : y ∈ S \ p.toFinset) (e : G.Adj x y)
    {i j} (ai : i ∈ slots G p x) (aj : j ∈ slots G p y) (lt : i < j) :
    i + 3 ≤ j := by
  obtain ⟨hi,a⟩ := mem_slots.mp ai
  obtain ⟨hj,b⟩ := mem_slots.mp aj
  exact h.gap (l := [y]) (by simp [e.ne]) (by simp [e]) (by simpa using And.intro hx hy) rfl hi hj a b lt

theorem edge_degree (h : Longest G S p) (m : p.length ≤ 10) {x y : V}
    (hx : x ∈ S \ p.toFinset) (hy : y ∈ S \ p.toFinset) (e : G.Adj x y) :
    deg G p.toFinset x ≤ 3 := by
  by_cases pos : 0 < deg G p.toFinset x
  · have := h.depth m x [y] (by simp [e.ne]) (by simp [e]) (by simpa using And.intro hx hy) pos
    simp only [List.length_cons,List.length_nil] at this
    omega
  · omega

theorem pair (h : Longest G S p) (m : p.length ≤ 10) {x y : V}
    (hx : x ∈ S \ p.toFinset) (hy : y ∈ S \ p.toFinset) (e : G.Adj x y) :
    deg G p.toFinset x + deg G p.toFinset y ≤ 5 := by
  by_contra! more
  have := h.edge_degree m hx hy e
  have := h.edge_degree m hy hx e.symm
  obtain ⟨a,b,c,ha,_,hc,amin,ab,bc,cmax⟩ := h.double_three m hx hy e (by omega)
  obtain ⟨d,r,s,_,hr,_,dmin,dr,rs,smax⟩ := h.double_three m hy hx e.symm (by omega)
  have := h.cross_gap hx hy e ha hr (by omega)
  have := h.cross_gap hy hx e.symm hr hc (by omega)
  omega

theorem four_slots (h : Longest G S p) (m : p.length ≤ 10) {x : V}
    (hx : x ∈ S \ p.toFinset) (d : deg G p.toFinset x = 4) :
    ∃ a b c r, a ∈ slots G p x ∧ b ∈ slots G p x ∧ c ∈ slots G p x ∧ r ∈ slots G p x ∧
      1 ≤ a ∧ a+2 ≤ b ∧ b+2 ≤ c ∧ c+2 ≤ r ∧ r+2 ≤ p.length ∧ p.length ≤ 10 := by
  rw [← h.slots_card] at d
  let f := (slots G p x).orderEmbOfFin d
  have mem (i : Fin 4) : f i ∈ slots G p x := orderEmbOfFin_mem _ _ i
  have bd (i : Fin 4) : 1 ≤ f i ∧ f i + 2 ≤ p.length := by
    obtain ⟨hi,a⟩ := mem_slots.mp (mem i)
    exact h.margin (l := []) (by simp) (by simp) (by simpa using hx) hi a
  exact ⟨f 0,f 1,f 2,f 3,mem _,mem _,mem _,mem _,(bd _).1,
    h.separated hx (mem _) (mem _) (f.strictMono (by decide)),
    h.separated hx (mem _) (mem _) (f.strictMono (by decide)),
    h.separated hx (mem _) (mem _) (f.strictMono (by decide)),(bd _).2,m⟩

end P11.Longest
