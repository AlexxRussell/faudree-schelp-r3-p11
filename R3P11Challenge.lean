module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Three-colour Ramsey number of the eleven-vertex path

This module states the exact evaluation `R_3(P_11) = 21` for the simple path `P_11` on eleven
vertices (ten edges), resolving the eleven-vertex case of the Faudree-Schelp three-colour path
Ramsey conjecture.

In addition to `R3P11.ramsey_eq_21` stated in terms of `SimpleGraph.pathGraph 11` and
`R3P11.multicolourRamsey`, we state definition-free upper and lower bounds directly for symmetric
colourings `c : Fin N → Fin N → Fin 3` and injective paths `f : Fin 11 → Fin N`.
-/

namespace R3P11

open SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` partitions the edges of `H`:
the colour classes cover `H` and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- The `k`-colour Ramsey number of `G`: the least `N` such that every `k`-edge-colouring of the
complete graph on `Fin N` contains a monochromatic copy of `G`. -/
noncomputable def multicolourRamsey {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, G ⊑ c i}

/-- Main theorem: the three-colour Ramsey number of the eleven-vertex path is `21`. -/
theorem ramsey_eq_21 :
    multicolourRamsey (SimpleGraph.pathGraph 11) 3 = 21 := by
  sorry

/-- Definition-free upper bound: every symmetric 3-edge-colouring of `K_21` contains a
monochromatic simple path on eleven vertices. -/
theorem raw_upper_bound_21 :
    ∀ c : Fin 21 → Fin 21 → Fin 3, (∀ x y, c x y = c y x) →
      ∃ k : Fin 3, ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
        ∀ i : Fin 10, c (f i.castSucc) (f i.succ) = k := by
  sorry

/-- Definition-free lower bound: there exists a symmetric 3-edge-colouring of `K_20` containing no
monochromatic simple path on eleven vertices. -/
theorem raw_lower_bound_20 :
    ∃ c : Fin 20 → Fin 20 → Fin 3, (∀ x y, c x y = c y x) ∧
      ¬ ∃ k : Fin 3, ∃ f : Fin 11 → Fin 20, Function.Injective f ∧
        ∀ i : Fin 10, c (f i.castSucc) (f i.succ) = k := by
  sorry

end R3P11
