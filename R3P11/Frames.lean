module

public import R3P11.Slots

@[expose] public section

namespace P11

structure Frame {V : Type} (G : SimpleGraph V) (S : Finset V) (p : List V)
    (n : ℕ) (D : List ℕ) (more : List (ℕ × ℕ)) (f : ℕ → V) : Prop where
  sub : ∀ i : ℕ, i < n → f i ∈ S
  inj : Set.InjOn f (Set.Iio n)
  base : ∀ (i : ℕ) (hi : i < p.length), f i = p[i]
  len : p.length ≤ n
  star : ∀ i ∈ D, G.Adj (f p.length) (f i)
  extra : ∀ e ∈ more, G.Adj (f e.1) (f e.2)

end P11
