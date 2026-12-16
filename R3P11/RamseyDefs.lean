module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Lattice.Nat

@[expose] public section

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

end R3P11
