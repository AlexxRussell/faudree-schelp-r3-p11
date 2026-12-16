import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Tactic.IntervalCases

namespace P11

def Free {V : Type} (c : V → V → Fin 3) : Prop :=
  ∀ i : Fin 3, ∀ p : List V, p.Nodup → p.IsChain (fun x y => c x y = i) → p.length ≤ 10

end P11
