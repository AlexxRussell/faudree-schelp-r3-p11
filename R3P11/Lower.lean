module

public import R3P11.Bridge
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

open SimpleGraph Finset

namespace P11

def half (x : Fin 20) : Bool := decide (x.val < 10)
def groupBit (x : Fin 20) : Bool := decide (x.val % 10 < 5)

def witness (x y : Fin 20) : Fin 3 :=
  if half x = half y then 0 else if groupBit x = groupBit y then 1 else 2

def coordinate (k : Fin 3) (x : Fin 20) : Bool :=
  if k = 0 then half x else if k = 1 then groupBit x else xor (half x) (groupBit x)

theorem witness_sym : ∀ x y, witness x y = witness y x := by
  intro x y
  simp only [witness, eq_comm]

theorem conserved : ∀ x y, coordinate (witness x y) x = coordinate (witness x y) y := by
  decide +kernel

theorem fiber_size : ∀ (k : Fin 3) (b : Bool),
    (univ.filter fun x : Fin 20 => coordinate k x = b).card = 10 := by
  decide +kernel

theorem witness_free :
    ¬ ∃ k : Fin 3, ∃ f : Fin 11 → Fin 20, Function.Injective f ∧
      ∀ i : Fin 10, witness (f i.castSucc) (f i.succ) = k := by
  rintro ⟨k, f, hi, hp⟩
  have const : ∀ i, coordinate k (f i) = coordinate k (f 0) := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have h := conserved (f j.castSucc) (f j.succ)
      rw [hp] at h
      exact h.symm.trans ih
  have sub : univ.image f ⊆ univ.filter fun x => coordinate k x = coordinate k (f 0) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, const j⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin, fiber_size] at h
  omega

theorem exclude_small (n : ℕ) (hn : n ≤ 20) :
    ¬ ∀ G : Fin 3 → SimpleGraph (Fin n), R3P11.IsEdgeColouring (⊤ : SimpleGraph (Fin n)) G →
      ∃ k, pathGraph 11 ⊑ G k := by
  intro h
  let g := Fin.castLE hn
  let c := fun x y => witness (g x) (g y)
  have sym : ∀ x y, c x y = c y x := fun _ _ => witness_sym _ _
  obtain ⟨k, f, hi, hp⟩ := (raw_iff c sym).mp (h _ (partition c sym))
  exact witness_free ⟨k, g ∘ f, (Fin.castLE_injective hn).comp hi, hp⟩

/-- Repeatedly restrict to the largest colour class at a pivot. The three paths
gain one vertex in total at each step. -/
private theorem three_paths {V : Type} [DecidableEq V] (c : V → V → Fin 3)
    (d : ℕ) (S : Finset V) (hs : 4^d ≤ S.card) :
    ∃ p : Fin 3 → List V,
      (∀ i, (p i).Nodup ∧ (p i).IsChain (fun x y => c x y = i) ∧ ∀ x ∈ p i, x ∈ S) ∧
      d ≤ (p 0).length + (p 1).length + (p 2).length := by
  induction d generalizing S with
  | zero => exact ⟨fun _ => [], by simp, by simp⟩
  | succ d ih =>
    rw [pow_succ] at hs
    have pos : 0 < 4^d := Nat.pow_pos (by decide)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have h : (univ : Finset (Fin 3)).card * 4^d ≤ (S.erase x).card := by
      rw [card_univ, Fintype.card_fin, card_erase_of_mem hx]
      omega
    obtain ⟨k, _, hk⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := c x) (fun _ _ => mem_univ _) univ_nonempty h
    obtain ⟨p, hp, hd⟩ := ih _ hk
    refine ⟨fun i => if i = k then x :: p i else p i, ?_, ?_⟩
    · intro i
      obtain ⟨hi, hc, hm⟩ := hp i
      have sub (y) (hy : y ∈ p i) := (mem_erase.mp (mem_filter.mp (hm y hy)).1)
      dsimp only
      split
      · next e =>
          rw [List.nodup_cons, List.isChain_cons]
          refine ⟨⟨fun a => (sub x a).1 rfl, hi⟩, ⟨?_, hc⟩, ?_⟩
          · intro y hy
            exact (mem_filter.mp (hm y (List.mem_of_mem_head? hy))).2.trans e.symm
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | a
            · exact hx
            · exact (sub y a).2
      · exact ⟨hi, hc, fun y a => (sub y a).2⟩
    · fin_cases k <;> simp <;> omega

theorem ramsey_nonempty :
    {n : ℕ | ∀ G : Fin 3 → SimpleGraph (Fin n), R3P11.IsEdgeColouring (⊤ : SimpleGraph (Fin n)) G →
      ∃ k, pathGraph 11 ⊑ G k}.Nonempty := by
  refine ⟨4^31, ?_⟩
  intro G hG
  obtain ⟨c, sym, rfl⟩ := read_partition G hG
  rw [raw_iff]
  by_contra h
  have free := (free_iff c).mpr h
  obtain ⟨p, hp, hd⟩ := three_paths c 31 univ (by rw [card_univ, Fintype.card_fin])
  have le (i) := free i _ (hp i).1 (hp i).2.1
  have := le 0
  have := le 1
  have := le 2
  omega

end P11
