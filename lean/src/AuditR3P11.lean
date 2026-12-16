import R3P11Main

theorem referee_raw_r3_p11_upper_bound :
    ∀ c : Fin 21 → Fin 21 → Fin 3, (∀ x y, c x y = c y x) →
      ∃ k : Fin 3, ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
        ∀ i : Fin 10, c (f i.castSucc) (f i.succ) = k :=
  R3P11Main.every_colouring

theorem referee_raw_r3_p11_lower_bound :
    ∃ c : Fin 20 → Fin 20 → Fin 3, (∀ x y, c x y = c y x) ∧
      ¬ ∃ k : Fin 3, ∃ f : Fin 11 → Fin 20, Function.Injective f ∧
        ∀ i : Fin 10, c (f i.castSucc) (f i.succ) = k :=
  ⟨P11.witness, P11.witness_sym, P11.witness_free⟩

set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.fieldNotation false

#check R3P11Main.r3_p11_lower_bound_20
#print axioms R3P11Main.r3_p11_lower_bound_20
#check R3P11Main.r3_p11_upper_bound_21
#print axioms R3P11Main.r3_p11_upper_bound_21
#check R3P11Main.r3_p11_eq_21
#print axioms R3P11Main.r3_p11_eq_21
#check referee_raw_r3_p11_upper_bound
#print axioms referee_raw_r3_p11_upper_bound
#check referee_raw_r3_p11_lower_bound
#print axioms referee_raw_r3_p11_lower_bound
