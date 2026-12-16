module

public import R3P11.Frames

@[expose] public section

/-! A route lists vertex indices. The first m vertices form a path and vertex m
has neighbours at the positions D. Further edges are listed explicitly.
Every forbidden edge has a witness route longer than the original path. -/

open SimpleGraph Finset

namespace P11.Routes

abbrev Arc := ℕ × ℕ
abbrev Block := List (Arc × List ℕ)

abbrev link (m : ℕ) (D : List ℕ) (E : List Arc) (i j : ℕ) :=
  (i+1 = j ∧ j < m) ∨ (j+1 = i ∧ i < m) ∨
  (i = m ∧ j ∈ D) ∨ (j = m ∧ i ∈ D) ∨ (i,j) ∈ E ∨ (j,i) ∈ E

abbrev Route (m n : ℕ) (D : List ℕ) (E : List Arc) (l : List ℕ) :=
  m < l.length ∧ l.Nodup ∧ (∀ i ∈ l, i < n) ∧ l.IsChain (link m D E)

abbrev Bans (m n : ℕ) (D : List ℕ) (E : List Arc) (B : Block) :=
  ∀ t ∈ B, Route m n D (t.1 :: E) t.2

def both (B : Block) : List Arc :=
  B.map Prod.fst ++ (B.map Prod.fst).map Prod.swap

abbrev Weight (m k : ℕ) (B : Block) :=
  (both B).Nodup ∧ (∀ e ∈ both B, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) ∧
    m*m + 2*k ≤ m + (both B).length + 8*m

abbrev Independent (m : ℕ) (D I : List ℕ) (B C : Block) :=
  I.Nodup ∧ m ≤ I.length + 6 ∧
  (∀ i ∈ I, i < m ∧ i ∉ D ∧ (i,m+1) ∈ both C ∧
      ∀ j ∈ I, i ≠ j → (i,j) ∈ both B) ∧
  Bans m (m+2) D [] C

abbrev TailData := List (ℕ × List ℕ × Block)

abbrev tailEdges (m i : ℕ) : List Arc := [(i,m+1),(m+1,m+2)]

abbrev Tails (m : ℕ) (D : List ℕ) (T : TailData) :=
  ∀ i ∈ List.range m, ∃ w ∈ T, i = w.1 ∧
    (Route m (m+3) D (tailEdges m i) w.2.1 ∨
      (Weight m 15 w.2.2 ∧ Bans m (m+3) D (tailEdges m i) w.2.2))

def Cases (m : ℕ) (D : List ℕ) : Prop :=
  ∃ (I : List ℕ) (B C : Block) (T : TailData),
    (Weight m 9 B ∧ Bans m (m+1) D [] B) ∧ Independent m D I B C ∧ Tails m D T

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
  {p : List V} {n : ℕ} {D : List ℕ} {E : List Arc} {f : ℕ → V} {B : Block}

omit [DecidableEq V] in
theorem impossible (h : Longest G S p) (r : Frame G S p n D E f)
    {l : List ℕ} (w : Route p.length n D E l) : False := by
  obtain ⟨size,nd,bd,ch⟩ := w
  have adj (i : ℕ) (hi : i + 1 < p.length) : G.Adj (f i) (f (i+1)) := by
    rw [r.base i (by omega),r.base _ hi]
    exact List.isChain_iff_getElem.mp h.ch i hi
  have seq : (l.map f).IsChain G.Adj := by
    rw [List.isChain_map]
    apply ch.imp
    intro i j a
    rcases a with ⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩|t|t
    · exact adj _ t
    · exact (adj _ t).symm
    · exact r.star _ t
    · exact (r.star _ t).symm
    · exact r.extra _ t
    · exact (r.extra _ t).symm
  have nodes : (l.map f).Nodup := nd.map_on fun i a j b => r.inj (bd i a) (bd j b)
  have sub : ∀ x ∈ l.map f, x ∈ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact r.sub i (bd i hi)
  have := h.best _ nodes seq sub
  rw [List.length_map] at this
  omega

omit [DecidableEq V] in
theorem missing (h : Longest G S p) (r : Frame G S p n D E f)
    (b : Bans p.length n D E B) {i j : ℕ} (mem : (i,j) ∈ both B) :
    ¬G.Adj (f i) (f j) := by
  have elim (t) (ht : t ∈ B) (a : G.Adj (f t.1.1) (f t.1.2)) : False := by
    have r' : Frame G S p n D (t.1 :: E) f := by
      refine ⟨r.sub,r.inj,r.base,r.len,r.star,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact a
      · exact r.extra _ he
    exact impossible h r' (b t ht)
  intro a
  rcases List.mem_append.mp mem with mem|mem
  · obtain ⟨t,ht,e⟩ := List.mem_map.mp mem
    exact elim t ht (by rw [e]; exact a)
  · rw [List.map_map] at mem
    obtain ⟨⟨⟨u,v⟩,w⟩,ht,e⟩ := List.mem_map.mp mem
    change (v,u) = (i,j) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact elim _ ht a.symm

theorem cap [DecidableRel G.Adj] (h : Longest G S p) (r : Frame G S p n D E f)
    {k : ℕ} (count : Weight p.length k B) (b : Bans p.length n D E B) :
    edges G p.toFinset + k ≤ 4 * p.length := by
  obtain ⟨nd,bd,lim⟩ := count
  let A := (p.toFinset ×ˢ p.toFinset).filter fun t => G.Adj t.1 t.2
  let g := fun t : Arc => (f t.1,f t.2)
  let W := (both B).toFinset.image g
  have size : W.card = (both B).length := by
    dsimp only [W]
    rw [card_image_iff.mpr, List.toFinset_card_of_nodup nd]
    intro a ha d hd eq
    obtain ⟨ha₁,ha₂,_⟩ := bd a (List.mem_toFinset.mp ha)
    obtain ⟨hd₁,hd₂,_⟩ := bd d (List.mem_toFinset.mp hd)
    exact Prod.ext (r.inj (ha₁.trans_le r.len) (hd₁.trans_le r.len) (Prod.mk.inj eq).1)
      (r.inj (ha₂.trans_le r.len) (hd₂.trans_le r.len) (Prod.mk.inj eq).2)
  have dis : Disjoint A W := by
    apply Finset.disjoint_left.mpr
    intro t ht hw
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hw
    exact missing h r b (List.mem_toFinset.mp hij) (mem_filter.mp ht).2
  have sub : A ∪ W ⊆ p.toFinset.offDiag := by
    intro t ht
    rw [mem_offDiag]
    rcases mem_union.mp ht with ha|hw
    · obtain ⟨e,adj⟩ := mem_filter.mp ha
      exact ⟨(mem_product.mp e).1,(mem_product.mp e).2,adj.ne⟩
    · obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hw
      obtain ⟨hi,hj,ne⟩ := bd _ (List.mem_toFinset.mp hij)
      change f i ∈ p.toFinset ∧ f j ∈ p.toFinset ∧ f i ≠ f j
      refine ⟨?_,?_,fun eq => ne (r.inj (hi.trans_le r.len) (hj.trans_le r.len) eq)⟩
      · rw [r.base i hi]
        exact List.mem_toFinset.mpr (List.getElem_mem hi)
      · rw [r.base j hj]
        exact List.mem_toFinset.mpr (List.getElem_mem hj)
  have q := card_le_card sub
  rw [card_union_of_disjoint dis, size, offDiag_card, List.toFinset_card_of_nodup h.nd] at q
  have dbl : 2 * edges G p.toFinset = A.card := double G _
  have sq : p.length ≤ p.length * p.length := Nat.le_mul_self _
  omega

end P11.Routes
