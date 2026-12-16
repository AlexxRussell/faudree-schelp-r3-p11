module

public import R3P11.R3P11Main

@[expose] public section

/-!
# Verified proof of `R_3(P_11) = 21`

This module proves all three statements from `R3P11Challenge` without any SAT dependency,
external certificate, or axiom beyond `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace R3P11

theorem ramsey_eq_21 :
    multicolourRamsey (SimpleGraph.pathGraph 11) 3 = 21 :=
  R3P11Main.r3_p11_eq_21

theorem raw_upper_bound_21 :
    ∀ c : Fin 21 → Fin 21 → Fin 3, (∀ x y, c x y = c y x) →
      ∃ k : Fin 3, ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
        ∀ i : Fin 10, c (f i.castSucc) (f i.succ) = k :=
  R3P11Main.every_colouring

theorem raw_lower_bound_20 :
    ∃ c : Fin 20 → Fin 20 → Fin 3, (∀ x y, c x y = c y x) ∧
      ¬ ∃ k : Fin 3, ∃ f : Fin 11 → Fin 20, Function.Injective f ∧
        ∀ i : Fin 10, c (f i.castSucc) (f i.succ) = k :=
  ⟨P11.witness, P11.witness_sym, P11.witness_free⟩

end R3P11
