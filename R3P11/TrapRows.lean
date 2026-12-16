module

public import R3P11.HostBase

@[expose] public section

/-! Four rows of degree at least seven in thirteen columns force a strong
separation. A fifth row of degree at least two cannot share any column
with them. Reserve two neighbors of that row, leaving eleven columns.
Among any three high rows two still meet in at least two columns. -/

namespace P11.Trap

variable {V : Type} [DecidableEq V]

def N (c : V → V → Fin 3) (i : Fin 3) (B : Finset V) (x : V) :=
  B.filter fun y => c x y = i

theorem takeNew {X : Finset V} (l : List V) (h : l.length < X.card) :
    ∃ z ∈ X, z ∉ l := by
  obtain ⟨z,hz,hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (List.toFinset_card_le (l := l)) h)
  exact ⟨z,hz,by simpa using hz'⟩

theorem two {X Y : Finset V} (h : 1 ≤ X.card) (g : 2 ≤ Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp h
  obtain ⟨y,hy,hxy⟩ := takeNew [x] g
  exact ⟨x,hx,y,hy,Ne.symm (by simpa using hxy)⟩

theorem three {X Y Z : Finset V} (h : 1 ≤ X.card) (g : 2 ≤ Y.card) (f : 3 ≤ Z.card) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx,y,hy,n⟩ := two h g
  obtain ⟨z,hz,nz⟩ := takeNew [x,y] f
  simp at nz
  exact ⟨x,hx,y,hy,z,hz,n,Ne.symm nz.1,Ne.symm nz.2⟩

theorem four {A : Finset V} (h : A.card = 4) :
    ∃ a b d e, a ∈ A ∧ b ∈ A ∧ d ∈ A ∧ e ∈ A ∧ [a,b,d,e].Nodup := by
  obtain ⟨a,b,d,e,hab,had,hae,hbd,hbe,hde,eq⟩ := Finset.card_eq_four.mp h
  exact ⟨a,b,d,e,by simp [eq],by simp [eq],by simp [eq],by simp [eq],
    by simp [hab,had,hae,hbd,hbe,hde]⟩

theorem pairBound {A B C : Finset V} (ha : A ⊆ C) (hb : B ⊆ C) :
    A.card + B.card ≤ C.card + (A ∩ B).card := by
  have := Finset.card_le_card (Finset.union_subset ha hb)
  have := Finset.card_union_add_card_inter A B
  omega

theorem tripleBound {A B C D : Finset V} (ha : A ⊆ D) (hb : B ⊆ D) (hc : C ⊆ D) :
    A.card + B.card + C.card ≤ D.card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card := by
  have h := pairBound (Finset.union_subset ha hb) hc
  rw [Finset.union_inter_distrib_right] at h
  have := Finset.card_union_le (A ∩ C) (B ∩ C)
  have := Finset.card_union_add_card_inter A B
  omega

structure Frame (V : Type) [DecidableEq V] where
  c : V → V → Fin 3
  i : Fin 3
  sym : ∀ x y, c x y = c y x
  free : Free c
  A : Finset V
  B : Finset V
  x : V
  p : V
  q : V
  out : x ∉ A
  outB : x ∉ B
  dj : Disjoint A B
  size : B.card = 13
  hp : p ∈ B
  hq : q ∈ B
  pq : p ≠ q
  xp : c x p = i
  xq : c x q = i
  high : ∀ a ∈ A, 7 ≤ (N c i B a).card

namespace Frame

variable (F : Frame V)

def R (a : V) := N F.c F.i F.B a \ {F.p,F.q}
def M (a b : V) := F.R a ∩ F.R b
def L (a b : V) := (F.M a b).card
def T (a : V) := F.c a F.p = F.i ∨ F.c a F.q = F.i
def D (a b : V) :=
  (F.c a F.p = F.i ∧ F.c b F.q = F.i) ∨ (F.c a F.q = F.i ∧ F.c b F.p = F.i)
def Q (a b d e : V) :=
  a ∈ F.A ∧ b ∈ F.A ∧ d ∈ F.A ∧ e ∈ F.A ∧ [a,b,d,e].Nodup

theorem flip (a b : V) : F.L a b = F.L b a := by simp only [L,M,Finset.inter_comm]

theorem sub (a : V) : F.R a ⊆ F.B \ {F.p,F.q} :=
  Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (Finset.Subset.refl _)

theorem eleven : (F.B \ {F.p,F.q}).card = 11 := by
  have hs : ({F.p,F.q} : Finset V) ⊆ F.B := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact F.hp
    · exact F.hq
  rw [Finset.card_sdiff_of_subset hs, F.size, Finset.card_pair F.pq]

theorem deg {a : V} (ha : a ∈ F.A) :
    5 ≤ (F.R a).card ∧ ((F.R a).card = 5 → F.c a F.p = F.i ∧ F.c a F.q = F.i) ∧
    ((F.R a).card ≤ 6 → F.T a) := by
  have hh := F.high a ha
  let U := N F.c F.i F.B a
  have h : (F.R a).card + (U ∩ {F.p,F.q}).card = U.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hU : 7 ≤ U.card := hh
  have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := {F.p,F.q}))
  rw [Finset.card_pair F.pq] at h2
  refine ⟨by omega, ?_, ?_⟩
  · intro h5
    have eq : U ∩ {F.p,F.q} = {F.p,F.q} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair F.pq]; omega)
    have hsub : ({F.p,F.q} : Finset V) ⊆ U := eq ▸ Finset.inter_subset_left (s₁ := U) (s₂ := {F.p,F.q})
    exact ⟨(Finset.mem_filter.mp (hsub (by simp : F.p ∈ ({F.p,F.q} : Finset V)))).2,
      (Finset.mem_filter.mp (hsub (by simp : F.q ∈ ({F.p,F.q} : Finset V)))).2⟩
  · intro h6
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (U ∩ {F.p,F.q}).card by omega)
    simp only [U,N,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,Finset.mem_filter] at hz
    unfold T
    grind

theorem lb (a b : V) : (F.R a).card + (F.R b).card ≤ 11 + F.L a b := by
  simpa only [F.eleven, L, M] using pairBound (F.sub a) (F.sub b)

theorem tri (a b d : V) :
    (F.R a).card + (F.R b).card + (F.R d).card ≤
      11 + F.L a b + F.L a d + F.L b d := by
  simpa only [F.eleven, L, M] using tripleBound (F.sub a) (F.sub b) (F.sub d)

theorem meet {a b d : V} (ha : a ∈ F.A) (hb : b ∈ F.A) (hd : d ∈ F.A) :
    2 ≤ F.L a b ∨ 2 ≤ F.L a d ∨ 2 ≤ F.L b d := by
  have := F.tri a b d
  have := (F.deg ha).1
  have := (F.deg hb).1
  have := (F.deg hd).1
  omega

theorem touch {a b : V} (ha : a ∈ F.A) (hb : b ∈ F.A) (h : F.L a b = 0) : F.T a := by
  have := F.lb a b
  have := (F.deg hb).1
  exact (F.deg ha).2.2 (by omega)

theorem cols {a b u : V} (h : u ∈ F.M a b) :
    u ∈ F.B ∧ u ≠ F.p ∧ u ≠ F.q ∧ F.c a u = F.i ∧ F.c b u = F.i := by
  simp only [M,R,N,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_insert,
    Finset.mem_singleton] at h
  grind

end Frame

end P11.Trap
