module

public import R3P11.Frames

@[expose] public section

/-! Index a longest path followed by up to three prescribed exterior
vertices, preserving all required adjacencies under the indexing. -/

namespace P11
open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
  {p : List V} {D : List ℕ}

theorem Frame.image {n : ℕ} {more : List (ℕ × ℕ)} {f : ℕ → V}
    (h : Frame G S p n D more f) : (range p.length).image f = p.toFinset := by
  ext x
  rw [mem_image,List.mem_toFinset,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,mem_range.mp hi,(h.base i _).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,mem_range.mpr hi,h.base i hi⟩

namespace Longest

private theorem index (h : Longest G S p) (x : V) (q : List V) (nd : (x::q).Nodup)
    (out : ∀ t ∈ x::q, t ∈ S \ p.toFinset) :
    ∃ f : ℕ → V, (∀ i : ℕ, i < p.length + (x::q).length → f i ∈ S) ∧
      Set.InjOn f (Set.Iio (p.length + (x::q).length)) ∧
      (∀ (i : ℕ) (hi : i < p.length), f i = p[i]) ∧
      ∀ (i : ℕ) (hi : i < (x::q).length), f (p.length + i) = (x::q)[i] := by
  let l := p ++ x::q
  let f := fun i => l.getD i x
  have nl : l.Nodup := h.nd.append nd (List.disjoint_left.mpr fun a ha hb =>
    (mem_sdiff.mp (out _ hb)).2 (List.mem_toFinset.mpr ha))
  have get (i : ℕ) (hi : i < p.length + (x::q).length) :
      f i = l[i]'(by simpa [l] using hi) := by
    have b : i < l.length := by simpa [l] using hi
    simp [f,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b]
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i hi
    rw [get i hi]
    rcases List.mem_append.mp (List.getElem_mem (l := l) (n := i) (by simpa [l] using hi)) with a|a
    · exact h.sub _ a
    exact (mem_sdiff.mp (out _ a)).1
  · intro i hi j hj eq
    rw [get i hi,get j hj] at eq
    exact nl.getElem_inj_iff.mp eq
  · intro i hi
    rw [get i (by omega)]
    exact List.getElem_append_left hi
  · intro i hi
    rw [get _ (by omega)]
    simp only [l,List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

variable [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem star {x : V} {f : ℕ → V}
    (hd : ∀ i ∈ D, i ∈ slots G p x)
    (base : ∀ (i : ℕ) (hi : i < p.length), f i = p[i]) (fx : f p.length = x) :
    ∀ i ∈ D, G.Adj (f p.length) (f i) := by
  intro i hi
  obtain ⟨lt,a⟩ := mem_slots.mp (hd i hi)
  rw [fx,base i lt]
  exact a

theorem frame0 (h : Longest G S p) {x : V} (hx : x ∈ S \ p.toFinset)
    (hd : ∀ i ∈ D, i ∈ slots G p x) :
    ∃ f, Frame G S p (p.length+1) D [] f ∧ f p.length = x := by
  obtain ⟨f,sub,inj,base,rest⟩ := h.index x [] (by simp) (by simpa using hx)
  have fx : f p.length = x := rest 0 (by simp)
  exact ⟨f,⟨sub,inj,base,by omega,star hd base fx,by simp⟩,fx⟩

theorem frame1 (h : Longest G S p) {x : V} (hx : x ∈ S \ p.toFinset)
    (hd : ∀ i ∈ D, i ∈ slots G p x) {y : V} (hy : y ∈ S \ p.toFinset) (ne : x ≠ y) :
    ∃ f, Frame G S p (p.length+2) D [] f ∧ f p.length = x ∧ f (p.length+1) = y := by
  obtain ⟨f,sub,inj,base,rest⟩ := h.index x [y] (by simp [ne]) (by simpa using And.intro hx hy)
  have fx : f p.length = x := rest 0 (by simp)
  exact ⟨f,⟨sub,inj,base,by omega,star hd base fx,by simp⟩,fx,rest 1 (by simp)⟩

theorem frame2 (h : Longest G S p) {x : V} (hx : x ∈ S \ p.toFinset)
    (hd : ∀ i ∈ D, i ∈ slots G p x) {y : V} (hy : y ∈ S \ p.toFinset) (ne : x ≠ y)
    {z : V} (hz : z ∈ S \ p.toFinset) (nz : x ≠ z) (e : G.Adj y z)
    {i : ℕ} (a : i ∈ slots G p y) :
    ∃ f, Frame G S p (p.length+3) D [(i,p.length+1),(p.length+1,p.length+2)] f := by
  obtain ⟨f,sub,inj,base,rest⟩ := h.index x [y,z] (by simp [ne,nz,e.ne])
    (by simpa using And.intro hx (And.intro hy hz))
  have fx : f p.length = x := rest 0 (by simp)
  have fy : f (p.length+1) = y := rest 1 (by simp)
  have fz : f (p.length+2) = z := rest 2 (by simp)
  refine ⟨f,sub,inj,base,by omega,star hd base fx,?_⟩
  obtain ⟨lt,ay⟩ := mem_slots.mp a
  simp [base i lt,fy,fz,ay.symm,e]

end Longest
end P11
