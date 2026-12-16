module

public import R3P11.OuterBase

@[expose] public section

/-! If all components have at most eight vertices, filling complete
eight-vertex blocks and one remainder is optimal. On 21 vertices this
gives at most 66 edges. A denser graph therefore has either a cut of
size 9 through 12 or a large component retaining almost all its edges. -/

namespace P11
open Finset

private def packed (n : ℕ) : ℕ :=
  n / 8 * 28 + n % 8 * (n % 8 - 1) / 2

private theorem packStep (n m : ℕ) (hn : n ≤ 21) (hm : m ≤ 8) :
    m * (m - 1) / 2 + packed n ≤ packed (n + m) := by
  have step : ∀ a : Fin 22, ∀ b : Fin 9,
      b.val * (b.val - 1) / 2 + packed a.val ≤ packed (a.val + b.val) := by
    decide +kernel
  exact step ⟨n,by omega⟩ ⟨m,by omega⟩

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem closedSplit {S R : Finset V} (sub : R ⊆ S)
    (cut : ∀ x ∈ R, ∀ y ∈ S \ R, ¬G.Adj x y) :
    edges G S = edges G R + edges G (S \ R) := by
  have zero : crossEdges G R (S \ R) = 0 := by
    unfold crossEdges
    rw [card_eq_zero,filter_eq_empty_iff]
    intro p hp
    exact cut _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
  rw [split_sub G sub,crossEdges_comm,zero,add_zero]

private theorem packedOrLarge (S : Finset V) (hs : S.card ≤ 21) :
    edges G S ≤ packed S.card ∨
    ∃ R ⊆ S, Conn G R ∧ (∀ x ∈ R, ∀ y ∈ S \ R, ¬G.Adj x y) ∧ 9 ≤ R.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · left
    simp [edges,orderedEdgesIn,packed]
  obtain ⟨R,sub,xr,con,cut⟩ := conn_piece G hx
  by_cases h : 9 ≤ R.card
  · exact .inr ⟨R,sub,con,cut,h⟩
  have ss : S \ R ⊂ S := ⟨sdiff_subset, fun rev => (mem_sdiff.mp (rev hx)).2 xr⟩
  have hr := (card_lt_card ss).le.trans hs
  rcases ih _ ss hr with small | ⟨A,ar,ac,cl,big⟩
  · left
    have step := packStep (S \ R).card R.card hr (by omega)
    rw [card_sdiff_add_card_eq_card sub] at step
    have b := complete_bound G R
    rw [closedSplit G sub cut]
    omega
  · refine .inr ⟨A,ar.trans sdiff_subset,ac,?_,big⟩
    intro u hu v hv e
    by_cases vr : v ∈ R
    · exact cut v vr u (ar hu) e.symm
    exact cl u hu v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,vr⟩,
      (mem_sdiff.mp hv).2⟩) e

theorem partition_cases (S : Finset V) (size : S.card = 21) (dense : 70 ≤ edges G S) :
    ∃ R ⊆ S, (∀ x ∈ R, ∀ y ∈ S \ R, ¬G.Adj x y) ∧
    ((R.card = 9 ∨ R.card = 10 ∨ R.card = 11 ∨ R.card = 12) ∨
     (Conn G R ∧ 13 ≤ R.card ∧ 70 ≤ edges G R + (21 - R.card) * (20 - R.card) / 2)) := by
  rcases packedOrLarge G S size.le with bound | ⟨R,sub,con,cut,big⟩
  · rw [size] at bound
    change edges G S ≤ 66 at bound
    omega
  refine ⟨R,sub,cut,?_⟩
  by_cases large : 13 ≤ R.card
  · refine .inr ⟨con,large,?_⟩
    have b := complete_bound G (S \ R)
    rw [card_sdiff_of_subset sub,size,show 21 - R.card - 1 = 20 - R.card by omega] at b
    rw [closedSplit G sub cut] at dense
    omega
  exact .inl (by omega)

end P11
