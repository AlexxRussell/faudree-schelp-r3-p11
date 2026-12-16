module

public import R3P11.Lower
public import R3P11.Heavy
public import R3P11.Core
public import R3P11.Combine

@[expose] public section

open SimpleGraph

namespace R3P11Main

/-- The explicit obstruction on twenty vertices restricts to every smaller order.
The independent finiteness proof justifies taking the infimum. -/
theorem r3_p11_lower_bound_20 :
    20 < R3P11.multicolourRamsey (SimpleGraph.pathGraph 11) 3 := by
  exact lt_of_not_ge fun h => P11.exclude_small _ h (Nat.sInf_mem P11.ramsey_nonempty)

theorem every_colouring (c : Fin 21 → Fin 21 → Fin 3) (sym : ∀ x y, c x y = c y x) :
    ∃ k : Fin 3, ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
      ∀ i : Fin 10, c (f i.castSucc) (f i.succ) = k := by
  by_contra no
  have free := (P11.free_iff c).mpr no
  apply P11.combine c sym free
  intro k S conn lo hi dense
  have short (p : List (Fin 21)) (nd : p.Nodup) (ch : p.IsChain (P11.graph c sym k).Adj) :
      p.length ≤ 10 := free k p nd (ch.imp fun _ _ e => e.2)
  exact P11.connected _ S short conn lo hi dense (P11.Routes.heavy conn)

theorem partition_upper (G : Fin 3 → SimpleGraph (Fin 21))
    (h : R3P11.IsEdgeColouring (⊤ : SimpleGraph (Fin 21)) G) :
    ∃ k, pathGraph 11 ⊑ G k := by
  obtain ⟨c, sym, rfl⟩ := P11.read_partition G h
  exact (P11.raw_iff c sym).mpr (every_colouring c sym)

theorem r3_p11_upper_bound_21 :
    R3P11.multicolourRamsey (SimpleGraph.pathGraph 11) 3 ≤ 21 := by
  unfold R3P11.multicolourRamsey
  exact Nat.sInf_le partition_upper

theorem r3_p11_eq_21 :
    R3P11.multicolourRamsey (SimpleGraph.pathGraph 11) 3 = 21 :=
  le_antisymm r3_p11_upper_bound_21 (Nat.succ_le_of_lt r3_p11_lower_bound_20)

end R3P11Main
