module

public import R3P11.Counts
public import R3P11.Rotate

@[expose] public section

/-! Edge bounds on the vertex set of a path having forbidden endpoints. -/

namespace P11
namespace Ends

open Finset

private def cap (m t : ℕ) : ℕ := (m-t) * (m-t-1) + 2 * (t * min t (m-1-t))

private theorem small : ∀ m t : Fin 11, 1 ≤ t.val → t.val ≤ m.val →
    (m.val ≤ 9 → cap m.val t.val ≤ 2 * (3*m.val+2)) ∧
    (m.val = 8 → cap m.val t.val ≤ 2 * 25) ∧
    (m.val = 10 → cap m.val t.val ≤ 2 * 37) ∧
    (m.val = 10 → 2 ≤ t.val → cap m.val t.val ≤ 2 * 32) ∧
    (m.val = 10 → 4 ≤ t.val → cap m.val t.val ≤ 2 * 31) := by
  decide +kernel

private def singletonCost (a : ℕ) : ℕ := 1 + (a-1)*(a-1)

private theorem special : ∀ a : Fin 11, 2 ≤ a.val →
    let n := 10-a.val
    let u := singletonCost a.val
    let b := min (n*(n-1) + 2*u) (n*9 + u)
    (a.val ≤ 8 → b ≤ 2*35) ∧ (a.val ≤ 7 → b ≤ 2*32) := by
  decide +kernel

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {P A : Finset V}

/-- Pay the full degree of each vertex in A and bound the remaining
induced subgraph by the complete graph. -/
private theorem incident (h : A ⊆ P) :
    2 * edges G P ≤ (P.card - A.card) * (P.card - A.card - 1) + 2 * crossEdges G A P := by
  have split := split_sub G h
  rw [crossEdges_comm] at split
  have ext := crossEdges_union_right G (S := A) (disjoint_sdiff : Disjoint A (P \ A))
  rw [union_sdiff_of_subset h] at ext
  change crossEdges G A P = orderedEdgesIn G A + _ at ext
  rw [← double] at ext
  have comp := complete_bound G (P \ A)
  rw [card_sdiff_of_subset h] at comp
  omega

private theorem degree_total (h : A ⊆ P) :
    2 * edges G P ≤ (P.card - A.card) * (P.card - 1) + crossEdges G A P := by
  have ext := crossEdges_union_left G (T := P) (disjoint_sdiff : Disjoint A (P \ A))
  rw [union_sdiff_of_subset h] at ext
  have c : crossEdges G (P \ A) P ≤ (P \ A).card * (P.card - 1) := by
    apply cut_bound
    intro x hx
    rw [← card_erase_of_mem (mem_sdiff.mp hx).1]
    exact card_le_card fun y hy => mem_erase.mpr
      ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
  rw [card_sdiff_of_subset h] at c
  rw [double]
  change crossEdges G P P ≤ _
  rw [ext, add_comm]
  exact Nat.add_le_add_right c _

private theorem exceptional {S : Finset V} (hp : P.card = 10)
    (ha : A ⊆ P) (a2 : 2 ≤ A.card) (hs : S ⊆ A) (ht : S.card = 1)
    (single : crossEdges G S P ≤ 1) (maxi : ∀ y ∈ A, deg G P y ≤ A.card - 1) :
    (A.card ≤ 8 → edges G P ≤ 35) ∧ (A.card ≤ 7 → edges G P ≤ 32) := by
  have cost : crossEdges G A P ≤ singletonCost A.card := by
    have left := crossEdges_union_left G (T := P) (disjoint_sdiff : Disjoint S (A \ S))
    rw [union_sdiff_of_subset hs] at left
    have rest : crossEdges G (A \ S) P ≤ (A \ S).card * (A.card - 1) :=
      cut_bound G fun y hy => maxi y (mem_sdiff.mp hy).1
    rw [card_sdiff_of_subset hs,ht] at rest
    rw [left]
    exact Nat.add_le_add single rest
  have b₁ := incident (G := G) ha
  have b₂ := degree_total (G := G) ha
  rw [hp] at b₁ b₂
  have am := card_le_card ha
  have arith := special ⟨A.card,by omega⟩ a2
  dsimp only at arith
  omega

end Ends

open Finset Ends

/-- If some vertices of a path can never be endpoints, count the possible
partners of a maximum-degree endpoint. Their degrees are bounded both by
their number (rotation) and by the degree of the chosen endpoint. -/
theorem endpoint_bounds {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} (path : ∃ x y, Span G P x y) (m : P.card ≤ 10)
    (D : Finset V) (ds : D ⊆ P) (dn : D.Nonempty)
    (d : ∀ x ∈ D, ∀ y, ¬ Span G P x y) :
    (P.card ≤ 9 → edges G P ≤ 3*P.card+2) ∧
    (P.card = 8 → edges G P ≤ 25) ∧
    (P.card = 10 → edges G P ≤ 37) ∧
    (P.card = 10 → 2 ≤ D.card → edges G P ≤ 35) ∧
    (P.card = 10 → 3 ≤ D.card → edges G P ≤ 32) ∧
    (P.card = 10 → (∀ x y, Span G P x y → 4 ≤ deg G P x) → edges G P ≤ 31) := by
  classical
  obtain ⟨z,hz⟩ := dn
  obtain ⟨u,v,uv⟩ := path
  have two : 2 ≤ P.card := one_lt_card.mpr
    ⟨z,ds hz,u,uv.left,fun eq => d z hz v (eq.symm ▸ uv)⟩
  let A := P.filter fun x => ∃ y, Span G P x y
  have sub : A ⊆ P := filter_subset _ _
  have acc : ∀ {x y}, Span G P x y → x ∈ A :=
    fun {x y} sp => mem_filter.mpr ⟨sp.left,y,sp⟩
  have a2 : 2 ≤ A.card := one_lt_card.mpr ⟨u,acc uv,v,acc uv.symm,uv.ne two⟩
  have dis : Disjoint A D := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨y,xy⟩ := (mem_filter.mp hx).2
    exact d x hy y xy
  have ad := card_le_card (union_subset sub ds)
  rw [card_union_of_disjoint dis] at ad
  obtain ⟨x,hx,maxi⟩ := exists_max_image A (deg G P) ⟨u,acc uv⟩
  obtain ⟨y,xy⟩ := (mem_filter.mp hx).2
  let S := P.filter (Span G P x)
  have nonempty : 1 ≤ S.card := card_pos.mpr ⟨y,mem_filter.mpr ⟨xy.right,xy⟩⟩
  have sa : S ⊆ A := fun _ hw => acc (mem_filter.mp hw).2.symm
  have sp := sa.trans sub
  have tm := card_le_card sp
  have rad : deg G P x ≤ A.card - 1 := by
    refine xy.degree_le.trans ?_
    rw [← card_erase_of_mem (acc xy.symm)]
    apply card_le_card
    intro w hw
    have h := (mem_filter.mp hw).2
    exact mem_erase.mpr ⟨(h.ne two).symm,acc h.symm⟩
  have degmax : deg G P x ≤ P.card - 1 - S.card := by
    have sep : Disjoint (P.filter (G.Adj x)) S := by
      refine disjoint_left.mpr ?_
      intro w hw hsw
      obtain ⟨r,hr⟩ := (mem_filter.mp hsw).2.cycle (mem_filter.mp hw).2 z (ds hz)
      exact d z hz r hr
    have incl : P.filter (G.Adj x) ∪ S ⊆ P.erase x := by
      intro w hw
      rcases mem_union.mp hw with hw | hw
      · exact mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,(mem_filter.mp hw).1⟩
      · exact mem_erase.mpr ⟨((mem_filter.mp hw).2.ne two).symm,sp hw⟩
    have cnt := card_le_card incl
    rw [card_union_of_disjoint sep,card_erase_of_mem xy.left] at cnt
    unfold deg
    omega
  have sumS : crossEdges G S P ≤ S.card * min S.card (P.card - 1 - S.card) := by
    apply cut_bound
    intro w hw
    exact le_min (mem_filter.mp hw).2.symm.degree_le ((maxi w (sa hw)).trans degmax)
  have bound : 2 * edges G P ≤ cap P.card S.card :=
    (incident sp).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 sumS) _)
  have facts := small ⟨P.card,by omega⟩ ⟨S.card,by omega⟩ nonempty tm
  dsimp only at facts
  have tight : P.card = 10 → (2 ≤ D.card → edges G P ≤ 35) ∧
      (3 ≤ D.card → edges G P ≤ 32) := by
    intro ten
    by_cases hs : S.card = 1
    · have single : crossEdges G S P ≤ 1 := by
        rw [hs,one_mul] at sumS
        exact sumS.trans (min_le_left _ _)
      have hard := exceptional ten sub a2 sa hs single
        (fun w hw => (maxi w hw).trans rad)
      omega
    · have easy := facts.2.2.2.1 ten (by omega)
      omega
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => (tight h).1,fun h => (tight h).2,?_⟩
  · have := facts.1 h
    omega
  · have := facts.2.1 h
    omega
  · have := facts.2.2.1 h
    omega
  · intro ten lower
    have four : 4 ≤ S.card := (lower y x xy.symm).trans xy.symm.degree_le
    have := facts.2.2.2.2 ten four
    omega

end P11
