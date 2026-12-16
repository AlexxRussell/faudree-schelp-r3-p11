module

public import R3P11.Partition
public import R3P11.Bridge
public import R3P11.Clique
public import R3P11.Bip
public import R3P11.Trap

@[expose] public section

/-! Reduction of a three-color obstruction to one dense connected component. -/

namespace P11

open Finset

variable (c : Fin 21 → Fin 21 → Fin 3) (sym : ∀ x y, c x y = c y x)

/-- Assign each of the 420 ordered pairs of distinct vertices to its color. -/
theorem dense_color : ∃ k, 70 ≤ edges (graph c sym k) univ := by
  let U : Finset (Fin 21) := univ
  have total : U.offDiag.card = ∑ k : Fin 3, 2 * edges (graph c sym k) U := by
    refine (card_eq_sum_card_fiberwise (s := U.offDiag) (t := univ)
      (f := fun p => c p.1 p.2) (fun _ _ => mem_univ _)).trans ?_
    refine sum_congr rfl fun k _ => ?_
    rw [double]
    unfold orderedEdgesIn
    apply congrArg Finset.card
    ext p
    rw [mem_filter,mem_filter,mem_offDiag,mem_product]
    simp only [graph,and_assoc]
  by_contra! small
  have bound : ∑ k : Fin 3, 2 * edges (graph c sym k) U ≤ ∑ _ : Fin 3, 138 := by
    apply sum_le_sum
    intro k _
    have h : edges (graph c sym k) U < 70 := small k
    omega
  rw [← total,offDiag_card] at bound
  simp [U] at bound

/-- The sparse cut gives a complete bipartite two-color host for orders
9 through 12.  In the larger components an independent set supplies
the extra seven-vertex clique on the thirteen-side or a full clique of
order fifteen, using the isolated vertex at order twenty. -/
theorem combine (free : Free c)
    (core : ∀ k (S : Finset (Fin 21)), Conn (graph c sym k) S → 13 ≤ S.card →
      S.card ≤ 21 →
      70 ≤ edges (graph c sym k) S + (21 - S.card) * (20 - S.card) / 2 →
      (S.card = 13 ∨ S.card = 20 ∨ S.card = 21) ∧
      ∃ I ⊆ S, Ind (graph c sym k) I ∧ S.card ≤ I.card + 6) : False := by
  obtain ⟨k,dense⟩ := dense_color c sym
  have size : (univ : Finset (Fin 21)).card = 21 := by simp
  obtain ⟨S,sub,cut,cases⟩ := partition_cases (graph c sym k) univ size dense
  let T := univ \ S
  have count : T.card + S.card = 21 := (card_sdiff_add_card_eq_card sub).trans size
  have dj : Disjoint S T := disjoint_sdiff
  have cross : ∀ x ∈ S, ∀ y ∈ T, c x y ≠ k := by
    intro x hx y hy eq
    exact cut x hx y hy ⟨fun e => (mem_sdiff.mp hy).2 (e ▸ hx),eq⟩
  have rev : ∀ x ∈ T, ∀ y ∈ S, c x y ≠ k :=
    fun x hx y hy e => cross y hy x hx ((sym y x).trans e)
  rcases cases with small | ⟨conn,lo,high⟩
  · by_cases left : S.card ≤ 10
    · exact bipartite c sym free k S T dj cross (by omega) (by omega)
    · exact bipartite c sym free k T S dj.symm rev (by omega) (by omega)
  obtain ⟨orders,I,inc,ind,n⟩ := core k S conn lo (by omega) high
  have cl : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → c x y ≠ k :=
    fun x hx y hy ne e => ind x hx y hy ⟨ne,e⟩
  rcases orders with s13 | s20 | s21
  · exact trap c sym free k T S I dj.symm rev inc cl (by omega) s13 (by omega)
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card by omega)
    have nz : z ∉ I := fun hz' => (mem_sdiff.mp hz).2 (inc hz')
    apply clique15 c sym free k (insert z I)
    · intro x hx y hy ne
      rcases mem_insert.mp hx with xz | xi <;> rcases mem_insert.mp hy with yz | yi
      · exact (ne (xz.trans yz.symm)).elim
      · exact xz.symm ▸ rev z hz y (inc yi)
      · exact yz.symm ▸ cross x (inc xi) z hz
      · exact cl x xi y yi ne
    · rw [card_insert_of_notMem nz]
      omega
  · exact clique15 c sym free k I cl (by omega)

end P11
