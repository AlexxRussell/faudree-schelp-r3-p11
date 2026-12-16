module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace P11

def Free {V : Type} (c : V → V → Fin 3) : Prop :=
  ∀ i : Fin 3, ∀ p : List V, p.Nodup → p.IsChain (fun x y => c x y = i) → p.length ≤ 10

end P11
