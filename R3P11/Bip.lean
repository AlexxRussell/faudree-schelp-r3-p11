module

public import R3P11.BipRows

@[expose] public section

namespace P11
open Finset

variable {V : Type} [DecidableEq V]

/-- On eleven columns, two rows with at least six neighbors always meet. -/
private theorem majority_cap (c : V → V → Fin 3) (sym : ∀ x y, c x y = c y x)
    (free : Free c) (i : Fin 3) (A B : Finset V) (dj : Disjoint A B)
    (size : B.card = 11) :
    (A.filter (fun a => 6 ≤ (B.filter (fun b => c a b = i)).card)).card ≤ 4 := by
  by_contra! large
  obtain ⟨S, sub, hs⟩ := exists_subset_card_eq (show 5 ≤ _ from large)
  have deg : ∀ a ∈ S, 6 ≤ (B.filter (fun b => c a b = i)).card :=
    fun a ha => (mem_filter.mp (sub ha)).2
  have sa : S ⊆ A := sub.trans (filter_subset _ _)
  obtain ⟨a, ha, b, hb, dis⟩ :=
    rows_disjoint c sym free i S B (dj.mono_left sa) hs 6 le_rfl (by omega) deg
  have lim := card_le_card (union_subset (filter_subset (fun x => c a x = i) B)
    (filter_subset (fun x => c b x = i) B))
  rw [card_union_of_disjoint dis] at lim
  have := deg a ha
  have := deg b hb
  omega

/-- In a two-color complete bipartite graph with at least nine rows and eleven
columns, five rows have the same majority color on a chosen eleven columns. -/
theorem bipartite (c : V → V → Fin 3) (sym : ∀ x y, c x y = c y x)
    (free : Free c) (k : Fin 3) (A B : Finset V) (dj : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, c x y ≠ k)
    (sizeA : 9 ≤ A.card) (sizeB : 11 ≤ B.card) : False := by
  obtain ⟨T, sub, ht⟩ := exists_subset_card_eq sizeB
  have two : ∀ k : Fin 3, ∃ i j : Fin 3, ∀ l : Fin 3, l ≠ k → l = i ∨ l = j := by
    decide +kernel
  obtain ⟨i, j, cover⟩ := two k
  let rows (l : Fin 3) := A.filter (fun a => 6 ≤ (T.filter (fun b => c a b = l)).card)
  have cap : ∀ l, (rows l).card ≤ 4 := fun l =>
    majority_cap c sym free l A T (dj.mono_right sub) ht
  have incl : A ⊆ rows i ∪ rows j := by
    intro a ha
    have split : T ⊆ T.filter (fun b => c a b = i) ∪ T.filter (fun b => c a b = j) := by
      intro b hb
      rcases cover (c a b) (cross a ha b (sub hb)) with e | e
      · exact mem_union_left _ (mem_filter.mpr ⟨hb, e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hb, e⟩)
    have cnt := (card_le_card split).trans (card_union_le _ _)
    simp only [rows, mem_union, mem_filter, ha, true_and]
    omega
  have cnt := (card_le_card incl).trans (card_union_le _ _)
  have := cap i
  have := cap j
  omega

end P11
