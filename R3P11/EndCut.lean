module

public import R3P11.Ends

@[expose] public section

namespace P11

open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {x y : V}

theorem Span.erase_left (h : Span G P x y) (hp : 2 ≤ P.card) :
    ∃ z, Span G (P.erase x) z y := by
  obtain ⟨l,nd,ch,rfl,hx,hy⟩ := h
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hx
  rw [List.toFinset_card_of_nodup nd] at hp
  cases t with
  | nil => simp at hp
  | cons z t =>
    obtain ⟨nx,rest⟩ := List.nodup_cons.mp nd
    refine ⟨z,z::t,rest,ch.tail,?_,rfl,hy⟩
    have miss : x ∉ (z::t).toFinset := fun h => nx (List.mem_toFinset.mp h)
    rw [List.toFinset_cons, List.toFinset_cons (a := x), erase_insert miss, List.toFinset_cons]

variable [DecidableRel G.Adj]

/-- An inaccessible vertex that stays inaccessible after any other vertex
is removed yields a stronger bound on a ten-vertex path. -/
theorem endpoint_cut (path : ∃ u v, Span G P u v) (hp : P.card = 10)
    (hx : x ∈ P) (d : ∀ y, ¬ Span G P x y)
    (er : ∀ z ∈ P, z ≠ x → ∀ y, ¬ Span G (P.erase z) x y) : edges G P ≤ 32 := by
  by_cases high : ∀ u v, Span G P u v → 4 ≤ deg G P u
  · have b := endpoint_bounds path hp.le {x} (singleton_subset_iff.mpr hx)
      (singleton_nonempty x) (by simpa using d)
    exact (b.2.2.2.2.2 hp high).trans (by omega)
  push Not at high
  obtain ⟨u,v,uv,low⟩ := high
  obtain ⟨w,path'⟩ := uv.erase_left (by omega)
  have ne : u ≠ x := fun eq => d v (eq ▸ uv)
  have hx' : x ∈ P.erase u := mem_erase.mpr ⟨ne.symm,hx⟩
  have len : (P.erase u).card = 9 := by rw [card_erase_of_mem uv.left,hp]
  have b := endpoint_bounds ⟨w,v,path'⟩ (by omega) {x} (singleton_subset_iff.mpr hx')
    (singleton_nonempty x) (by simpa using er u uv.left ne)
  have c := b.1 len.le
  rw [erase_edges G uv.left]
  omega

end P11
